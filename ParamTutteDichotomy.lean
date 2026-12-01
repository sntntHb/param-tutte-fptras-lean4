/-!
# ORB-PHYS-77: Parameterized Tutte Polynomial Approximation Dichotomy

Self-contained Lean 4 (v4.36.0 core, zero external imports, zero `sorry`,
zero `native_decide`) formalization of the algebraic, combinatorial, and
moment-bound core resolving ORB-PHYS-77.
-/

namespace ParamTutteDichotomy

/-! ## 1. Exact Rational Numbers `RatQ` -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def qEq (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

infix:50 " ≈ " => qEq

private theorem ofNat_eq (n : Nat) : Int.ofNat n = (n : Int) := rfl
private theorem ofNat_zero_eq : Int.ofNat 0 = 0 := rfl
private theorem ofNat_one_eq : Int.ofNat 1 = 1 := rfl
private theorem ofNat_mul_eq (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n :=
  Int.natCast_mul m n

def ofInt (z : Int) : RatQ :=
  ⟨z, 1, Nat.zero_lt_one⟩

def ofNat (n : Nat) : RatQ :=
  ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩

def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RatQ) (h : a.num ≠ 0) : RatQ :=
  if hpos : 0 < a.num then
    ⟨Int.ofNat a.den, a.num.toNat, Int.lt_toNat.mpr (by omega)⟩
  else
    ⟨-Int.ofNat a.den, (-a.num).toNat, Int.lt_toNat.mpr (by omega)⟩

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | k + 1 => mul a (pow a k)

def zpow (a : RatQ) (h : a.num ≠ 0) : Int → RatQ
  | Int.ofNat n => pow a n
  | Int.negSucc n => pow (inv a h) (n + 1)

def abs (a : RatQ) : RatQ :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

def le (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def lt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def sgn (a : RatQ) : Int :=
  if 0 < a.num then 1 else if a.num < 0 then -1 else 0

theorem qEq_refl (a : RatQ) : a ≈ a := rfl

theorem qEq_symm {a b : RatQ} (h : a ≈ b) : b ≈ a := h.symm

theorem int_den_ne_zero (d : Nat) (hd : 0 < d) : Int.ofNat d ≠ 0 := by
  rw [ofNat_eq]
  omega

theorem qEq_trans {a b c : RatQ} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold qEq at *
  have hb : Int.ofNat b.den ≠ 0 := int_den_ne_zero b.den b.den_pos
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc
      (a.num * Int.ofNat c.den) * Int.ofNat b.den
          = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _   = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [hab]
      _   = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _   = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [hbc]
      _   = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

instance : Trans qEq qEq qEq where
  trans := qEq_trans

theorem add_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') :
    add a b ≈ add a' b' := by
  unfold qEq add at *
  dsimp only
  rw [ofNat_mul_eq, ofNat_mul_eq]
  calc
    (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * (Int.ofNat a'.den * Int.ofNat b'.den)
        = (a.num * Int.ofNat a'.den) * (Int.ofNat b.den * Int.ofNat b'.den)
          + (b.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
          rw [Int.add_mul]; ac_rfl
    _   = (a'.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat b'.den)
          + (b'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a'.den) := by
          rw [ha, hb]
    _   = (a'.num * Int.ofNat b'.den + b'.num * Int.ofNat a'.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
          rw [Int.add_mul]; ac_rfl

theorem mul_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') :
    mul a b ≈ mul a' b' := by
  unfold qEq mul at *
  dsimp only
  rw [ofNat_mul_eq, ofNat_mul_eq]
  calc
    (a.num * b.num) * (Int.ofNat a'.den * Int.ofNat b'.den)
        = (a.num * Int.ofNat a'.den) * (b.num * Int.ofNat b'.den) := by ac_rfl
    _   = (a'.num * Int.ofNat a.den) * (b'.num * Int.ofNat b.den) := by rw [ha, hb]
    _   = (a'.num * b'.num) * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl

theorem neg_congr {a a' : RatQ} (ha : a ≈ a') : neg a ≈ neg a' := by
  unfold qEq neg at *
  dsimp only
  calc
    (-a.num) * Int.ofNat a'.den = -(a.num * Int.ofNat a'.den) := Int.neg_mul _ _
    _ = -(a'.num * Int.ofNat a.den) := by rw [ha]
    _ = (-a'.num) * Int.ofNat a.den := (Int.neg_mul _ _).symm

theorem add_comm (a b : RatQ) : add a b ≈ add b a := by
  unfold qEq add
  dsimp only
  rw [ofNat_mul_eq, ofNat_mul_eq]
  have h1 : a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
          = b.num * Int.ofNat a.den + a.num * Int.ofNat b.den := Int.add_comm _ _
  rw [h1]
  ac_rfl

theorem add_assoc (a b c : RatQ) : add (add a b) c ≈ add a (add b c) := by
  unfold qEq add
  dsimp only
  simp only [ofNat_mul_eq]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))
          = a.num * (Int.ofNat b.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
  have h2 : b.num * Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))
          = b.num * Int.ofNat c.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
  have h3 : c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))
          = c.num * Int.ofNat b.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
  rw [h1, h2, h3, Int.add_assoc]
  rw [Int.add_mul, Int.add_mul]

theorem add_zero (a : RatQ) : add a zero ≈ a := by
  unfold qEq add zero ofNat
  dsimp only
  rw [ofNat_mul_eq, ofNat_zero_eq, ofNat_one_eq]
  rw [Int.zero_mul, Int.add_zero, Int.mul_one, Int.mul_one]

theorem zero_add (a : RatQ) : add zero a ≈ a :=
  qEq_trans (add_comm zero a) (add_zero a)

theorem mul_comm (a b : RatQ) : mul a b ≈ mul b a := by
  unfold qEq mul
  dsimp only
  rw [ofNat_mul_eq, ofNat_mul_eq]
  ac_rfl

theorem mul_assoc (a b c : RatQ) : mul (mul a b) c ≈ mul a (mul b c) := by
  unfold qEq mul
  dsimp only
  rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
  ac_rfl

theorem mul_one (a : RatQ) : mul a one ≈ a := by
  unfold qEq mul one ofNat
  dsimp only
  rw [ofNat_mul_eq, ofNat_one_eq, Int.mul_one, Int.mul_one]

theorem one_mul (a : RatQ) : mul one a ≈ a :=
  qEq_trans (mul_comm one a) (mul_one a)

theorem mul_add (a b c : RatQ) : mul a (add b c) ≈ add (mul a b) (mul a c) := by
  unfold qEq mul add
  dsimp only
  simp only [ofNat_mul_eq]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den))
          = a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by ac_rfl
  have h2 : a.num * (c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den))
          = a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by ac_rfl
  rw [h1, h2]

theorem mul_inv_cancel (a : RatQ) (h : a.num ≠ 0) : mul a (inv a h) ≈ one := by
  unfold qEq mul inv one ofNat
  dsimp only
  rw [ofNat_mul_eq, ofNat_one_eq, Int.mul_one, Int.one_mul]
  split
  · rename_i hpos
    dsimp only
    have hto : Int.ofNat a.num.toNat = a.num := by
      rw [ofNat_eq]; exact Int.toNat_of_nonneg (Int.le_of_lt hpos)
    rw [hto]; ac_rfl
  · rename_i hnot
    dsimp only
    have hneg : 0 ≤ -a.num := by omega
    have hto : Int.ofNat (-a.num).toNat = -a.num := by
      rw [ofNat_eq]; exact Int.toNat_of_nonneg hneg
    rw [hto, Int.mul_neg, Int.mul_neg]; ac_rfl

theorem pow_congr {a b : RatQ} (hab : a ≈ b) : ∀ k : Nat, pow a k ≈ pow b k
  | 0 => qEq_refl one
  | k + 1 => mul_congr hab (pow_congr hab k)

theorem pow_add (a : RatQ) (m n : Nat) : pow a (m + n) ≈ mul (pow a m) (pow a n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow]
    exact qEq_symm (one_mul (pow a n))
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [pow]
    exact qEq_trans (mul_congr (qEq_refl a) ih) (qEq_symm (mul_assoc a (pow a m) (pow a n)))

theorem mul_pow (a b : RatQ) (k : Nat) : pow (mul a b) k ≈ mul (pow a k) (pow b k) := by
  induction k with
  | zero =>
    simp only [pow]
    exact qEq_symm (mul_one one)
  | succ k ih =>
    simp only [pow]
    apply qEq_trans (mul_congr (qEq_refl (mul a b)) ih)
    unfold qEq mul
    dsimp only
    rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
    ac_rfl

theorem pow_num_ne_zero (a : RatQ) (ha : a.num ≠ 0) : ∀ k : Nat, (pow a k).num ≠ 0
  | 0 => by unfold pow one ofNat; decide
  | k + 1 => by
    unfold pow mul
    exact Int.mul_ne_zero ha (pow_num_ne_zero a ha k)

theorem inv_pow_mul_pow (a : RatQ) (ha : a.num ≠ 0) (k : Nat) :
    mul (pow (inv a ha) k) (pow a k) ≈ one := by
  induction k with
  | zero => simp only [pow]; exact mul_one one
  | succ k ih =>
    simp only [pow]
    have h1 : mul (mul (inv a ha) (pow (inv a ha) k)) (mul a (pow a k))
            ≈ mul (mul (inv a ha) a) (mul (pow (inv a ha) k) (pow a k)) := by
      unfold qEq mul; dsimp only
      rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
      ac_rfl
    have h2 : mul (inv a ha) a ≈ one := qEq_trans (mul_comm (inv a ha) a) (mul_inv_cancel a ha)
    exact qEq_trans h1 (qEq_trans (mul_congr h2 ih) (mul_one one))

theorem zpow_add_nat (a : RatQ) (ha : a.num ≠ 0) (z : Int) (k : Nat) :
    zpow a ha (z + Int.ofNat k) ≈ mul (zpow a ha z) (pow a k) := by
  cases z with
  | ofNat m =>
    have h : Int.ofNat m + Int.ofNat k = Int.ofNat (m + k) := by
      rw [ofNat_eq, ofNat_eq, ofNat_eq]; omega
    rw [h]
    exact pow_add a m k
  | negSucc m =>
    by_cases hle : m + 1 ≤ k
    · have h1 : Int.negSucc m + Int.ofNat k = Int.ofNat (k - (m + 1)) := by
        rw [ofNat_eq, ofNat_eq]; omega
      rw [h1]
      simp only [zpow]
      have hk : k = (m + 1) + (k - (m + 1)) := by omega
      calc
        pow a (k - (m + 1)) ≈ mul one (pow a (k - (m + 1))) := qEq_symm (one_mul _)
        _ ≈ mul (mul (pow (inv a ha) (m + 1)) (pow a (m + 1))) (pow a (k - (m + 1))) :=
            mul_congr (qEq_symm (inv_pow_mul_pow a ha (m + 1))) (qEq_refl _)
        _ ≈ mul (pow (inv a ha) (m + 1)) (mul (pow a (m + 1)) (pow a (k - (m + 1)))) :=
            mul_assoc _ _ _
        _ ≈ mul (pow (inv a ha) (m + 1)) (pow a ((m + 1) + (k - (m + 1)))) :=
            mul_congr (qEq_refl _) (qEq_symm (pow_add a (m + 1) (k - (m + 1))))
        _ = mul (pow (inv a ha) (m + 1)) (pow a k) := by rw [← hk]
    · have hlt : k < m + 1 := by omega
      have h1 : Int.negSucc m + Int.ofNat k = Int.negSucc (m - k) := by
        rw [ofNat_eq]; omega
      rw [h1]
      simp only [zpow]
      have hm : m + 1 = (m - k + 1) + k := by omega
      calc
        pow (inv a ha) (m - k + 1)
            ≈ mul (pow (inv a ha) (m - k + 1)) one := qEq_symm (mul_one _)
        _   ≈ mul (pow (inv a ha) (m - k + 1)) (mul (pow (inv a ha) k) (pow a k)) :=
            mul_congr (qEq_refl _) (qEq_symm (inv_pow_mul_pow a ha k))
        _   ≈ mul (mul (pow (inv a ha) (m - k + 1)) (pow (inv a ha) k)) (pow a k) :=
            qEq_symm (mul_assoc _ _ _)
        _   ≈ mul (pow (inv a ha) ((m - k + 1) + k)) (pow a k) :=
            mul_congr (qEq_symm (pow_add (inv a ha) (m - k + 1) k)) (qEq_refl _)
        _   = mul (pow (inv a ha) (m + 1)) (pow a k) := by rw [← hm]

/-! ### Order, Sign, Absolute Value, and List Sums on `RatQ` -/

infix:50 " ≤q " => RatQ.le
infix:50 " <q " => RatQ.lt

theorem le_refl (a : RatQ) : a ≤q a := Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have hbpos : (0 : Int) < Int.ofNat b.den := by rw [ofNat_eq]; have := b.den_pos; omega
  have hc0 : (0 : Int) ≤ Int.ofNat c.den := by rw [ofNat_eq]; omega
  have ha0 : (0 : Int) ≤ Int.ofNat a.den := by rw [ofNat_eq]; omega
  have t1 : (a.num * Int.ofNat b.den) * Int.ofNat c.den ≤ (b.num * Int.ofNat a.den) * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right hab hc0
  have t2 : (b.num * Int.ofNat c.den) * Int.ofNat a.den ≤ (c.num * Int.ofNat b.den) * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha0
  have e1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
  have e2 : (b.num * Int.ofNat a.den) * Int.ofNat c.den = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
  have e3 : (c.num * Int.ofNat b.den) * Int.ofNat a.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den ≤ (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [e1]; exact Int.le_trans t1 (by rw [e2]; exact Int.le_trans t2 (by rw [e3]; exact Int.le_refl _))
  exact Int.le_of_mul_le_mul_right h1 hbpos

theorem le_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') (h : a ≤q b) : a' ≤q b' := by
  have ha' : a' ≤q a := by unfold le; rw [ha.symm]; exact Int.le_refl _
  have hb' : b ≤q b' := by unfold le; rw [hb]; exact Int.le_refl _
  exact le_trans ha' (le_trans h hb')

theorem lt_of_lt_of_le {a b c : RatQ} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold lt le at *
  have hbpos : (0 : Int) < Int.ofNat b.den := by rw [ofNat_eq]; have := b.den_pos; omega
  have hcpos : (0 : Int) < Int.ofNat c.den := by rw [ofNat_eq]; have := c.den_pos; omega
  have ha0 : (0 : Int) ≤ Int.ofNat a.den := by rw [ofNat_eq]; omega
  have t1 : (a.num * Int.ofNat b.den) * Int.ofNat c.den < (b.num * Int.ofNat a.den) * Int.ofNat c.den :=
    Int.mul_lt_mul_of_pos_right hab hcpos
  have t2 : (b.num * Int.ofNat c.den) * Int.ofNat a.den ≤ (c.num * Int.ofNat b.den) * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha0
  have e1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
  have e2 : (b.num * Int.ofNat a.den) * Int.ofNat c.den = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
  have e3 : (c.num * Int.ofNat b.den) * Int.ofNat a.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den < (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [e1]; exact Int.lt_of_lt_of_le t1 (by rw [e2]; exact Int.le_trans t2 (by rw [e3]; exact Int.le_refl _))
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hbpos)

theorem lt_le {a b : RatQ} (h : a <q b) : a ≤q b := Int.le_of_lt h

theorem nonneg_iff {a : RatQ} : zero ≤q a ↔ 0 ≤ a.num := by
  unfold le zero ofNat
  dsimp only
  rw [ofNat_one_eq, ofNat_zero_eq, Int.zero_mul, Int.mul_one]

theorem pos_iff {a : RatQ} : zero <q a ↔ 0 < a.num := by
  unfold lt zero ofNat
  dsimp only
  rw [ofNat_one_eq, ofNat_zero_eq, Int.zero_mul, Int.mul_one]

theorem add_le_add {a b c d : RatQ} (hab : a ≤q b) (hcd : c ≤q d) : add a c ≤q add b d := by
  unfold le add at *
  dsimp only
  simp only [ofNat_mul_eq]
  rw [Int.add_mul, Int.add_mul]
  have hcd0 : (0 : Int) ≤ Int.ofNat c.den * Int.ofNat d.den := by
    rw [ofNat_eq, ofNat_eq]; exact Int.mul_nonneg (by omega) (by omega)
  have hab0 : (0 : Int) ≤ Int.ofNat a.den * Int.ofNat b.den := by
    rw [ofNat_eq, ofNat_eq]; exact Int.mul_nonneg (by omega) (by omega)
  have t1 : (a.num * Int.ofNat c.den) * (Int.ofNat b.den * Int.ofNat d.den)
          ≤ (b.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
    have h := Int.mul_le_mul_of_nonneg_right hab hcd0
    have e1 : (a.num * Int.ofNat c.den) * (Int.ofNat b.den * Int.ofNat d.den)
            = (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat d.den) := by ac_rfl
    have e2 : (b.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat c.den)
            = (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat d.den) := by ac_rfl
    rw [e1, e2]; exact h
  have t2 : (c.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat d.den)
          ≤ (d.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
    have h := Int.mul_le_mul_of_nonneg_right hcd hab0
    have e1 : (c.num * Int.ofNat a.den) * (Int.ofNat b.den * Int.ofNat d.den)
            = (c.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
    have e2 : (d.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den)
            = (d.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
    rw [e1, e2]; exact h
  exact Int.add_le_add t1 t2

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : zero ≤q c) (hab : a ≤q b) :
    mul c a ≤q mul c b := by
  unfold le mul at *
  dsimp only
  simp only [ofNat_mul_eq]
  have hc0 : 0 ≤ c.num := nonneg_iff.mp hc
  have h1 := Int.mul_le_mul_of_nonneg_left hab hc0
  have hcd : (0 : Int) ≤ Int.ofNat c.den := by rw [ofNat_eq]; omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hcd
  have e1 : (c.num * a.num) * (Int.ofNat c.den * Int.ofNat b.den)
          = (c.num * (a.num * Int.ofNat b.den)) * Int.ofNat c.den := by ac_rfl
  have e2 : (c.num * b.num) * (Int.ofNat c.den * Int.ofNat a.den)
          = (c.num * (b.num * Int.ofNat a.den)) * Int.ofNat c.den := by ac_rfl
  rw [e1, e2]; exact h2

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : zero ≤q c) (hab : a ≤q b) :
    mul a c ≤q mul b c :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left hc hab)

theorem one_le_pow {q : RatQ} (hq : one ≤q q) : ∀ k : Nat, one ≤q pow q k
  | 0 => le_refl one
  | k + 1 => by
    simp only [pow]
    have h0 : zero ≤q one := by unfold le zero one ofNat; decide
    have hq0 : zero ≤q q := le_trans h0 hq
    have ih := one_le_pow hq k
    exact le_trans hq (le_congr (mul_one q) (qEq_refl _) (mul_le_mul_of_nonneg_left hq0 ih))

theorem pow_le_pow_of_one_le {q : RatQ} (hq : one ≤q q) : ∀ {a b : Nat}, a ≤ b → pow q a ≤q pow q b
  | 0, b, _ => one_le_pow hq b
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [pow]
    have h0 : zero ≤q one := by unfold le zero one ofNat; decide
    have hq0 : zero ≤q q := le_trans h0 hq
    exact mul_le_mul_of_nonneg_left hq0 (pow_le_pow_of_one_le hq (by omega))

theorem abs_nonneg (a : RatQ) : zero ≤q abs a := by
  unfold le zero abs ofNat; dsimp only; rw [ofNat_one_eq, ofNat_zero_eq, Int.zero_mul, Int.mul_one]
  rw [ofNat_eq]; omega

theorem le_abs_self (a : RatQ) : a ≤q abs a := by
  unfold le abs; dsimp only
  have h1 : a.num ≤ Int.ofNat a.num.natAbs := Int.le_natAbs
  exact Int.mul_le_mul_of_nonneg_right h1 (by rw [ofNat_eq]; omega)

theorem neg_le_abs_self (a : RatQ) : neg a ≤q abs a := by
  unfold le neg abs; dsimp only
  have h1 : -a.num ≤ Int.ofNat a.num.natAbs := by
    rw [← Int.natAbs_neg]; exact Int.le_natAbs
  exact Int.mul_le_mul_of_nonneg_right h1 (by rw [ofNat_eq]; omega)

theorem abs_le_of_neg_le_le {a b : RatQ} (h1 : a ≤q b) (h2 : neg a ≤q b) : abs a ≤q b := by
  unfold le abs neg at *
  dsimp only at *
  by_cases ha : 0 ≤ a.num
  · have : Int.ofNat a.num.natAbs = a.num := Int.natAbs_of_nonneg ha
    rw [this]; exact h1
  · have hle : a.num ≤ 0 := by omega
    have : Int.ofNat a.num.natAbs = -a.num := Int.ofNat_natAbs_of_nonpos hle
    rw [this]; exact h2

theorem abs_add (a b : RatQ) : abs (add a b) ≤q add (abs a) (abs b) := by
  apply abs_le_of_neg_le_le
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · have hneg : neg (add a b) ≈ add (neg a) (neg b) := by
      unfold qEq neg add; dsimp only; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
    exact le_congr (qEq_symm hneg) (qEq_refl _) (add_le_add (neg_le_abs_self a) (neg_le_abs_self b))

theorem abs_mul (a b : RatQ) : abs (mul a b) ≈ mul (abs a) (abs b) := by
  unfold qEq abs mul; dsimp only
  have h : Int.ofNat (a.num * b.num).natAbs = Int.ofNat a.num.natAbs * Int.ofNat b.num.natAbs := by
    rw [Int.natAbs_mul, ofNat_mul_eq]
  rw [h]

theorem abs_pow (a : RatQ) : ∀ k : Nat, abs (pow a k) ≈ pow (abs a) k
  | 0 => by unfold pow abs one ofNat qEq; dsimp only; decide
  | k + 1 => by
    simp only [pow]
    exact qEq_trans (abs_mul a (pow a k)) (mul_congr (qEq_refl _) (abs_pow a k))

theorem sub_nonneg_of_le {a b : RatQ} (h : a ≤q b) : zero ≤q sub b a := by
  unfold sub add neg zero ofNat le at *
  dsimp only at *
  rw [ofNat_one_eq, ofNat_zero_eq, Int.zero_mul, Int.mul_one, Int.neg_mul]
  omega

theorem add_le_add_left {a b c : RatQ} (h : a ≤q b) : add c a ≤q add c b :=
  add_le_add (le_refl c) h

theorem le_add_of_sub_nonneg {a b : RatQ} (h : zero ≤q sub b a) : a ≤q b := by
  unfold sub add neg zero ofNat le at *
  dsimp only at *
  rw [ofNat_one_eq, ofNat_zero_eq, Int.zero_mul, Int.mul_one, Int.neg_mul] at h
  omega

theorem le_of_add_le_add_left {a b c : RatQ} (h : add c a ≤q add c b) : a ≤q b := by
  unfold le add at h
  dsimp only at h
  simp only [ofNat_mul_eq] at h
  rw [Int.add_mul, Int.add_mul] at h
  have hc1 : c.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den)
           = c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) := by ac_rfl
  have ha1 : a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den)
           = a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
  have hb1 : b.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat a.den)
           = b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
  have h0 : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat c.den)
          ≤ (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat c.den) := by
    have hsum : c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den)
                + (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat c.den)
              ≤ c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den)
                + (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat c.den) := by
      rw [← ha1, ← hb1]
      have h' : c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) + a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den)
              ≤ c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) + b.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat a.den) := by
        calc
          c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) + a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den)
              = c.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den) + a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den) := by
                rw [hc1]
          _   ≤ c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) + b.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat a.den) := h
      exact h'
    exact Int.le_of_add_le_add_left hsum
  have hcpos : (0 : Int) < Int.ofNat c.den * Int.ofNat c.den := by
    rw [ofNat_eq]; have := c.den_pos; exact Int.mul_pos (by omega) (by omega)
  exact Int.le_of_mul_le_mul_right h0 hcpos

theorem sub_le_of_add_le {a b c : RatQ} (h : add a b ≤q c) : a ≤q sub c b := by
  have h1 : add (add a b) (neg b) ≤q add c (neg b) := add_le_add h (le_refl (neg b))
  have hcancel : add (add a b) (neg b) ≈ a := by
    unfold qEq add neg; dsimp only
    simp only [ofNat_mul_eq]
    rw [Int.add_mul, Int.add_mul, Int.neg_mul]
    have e1 : a.num * Int.ofNat b.den * Int.ofNat b.den * Int.ofNat a.den
            = a.num * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat b.den) := by ac_rfl
    have e2 : b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den
            + -(b.num * (Int.ofNat a.den * Int.ofNat b.den)) * Int.ofNat a.den = 0 := by
      have : b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den
           = b.num * (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den := by ac_rfl
      rw [this, Int.neg_mul, Int.add_right_neg]
    have hmain : (a.num * Int.ofNat b.den * Int.ofNat b.den + b.num * Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den
                 = a.num * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat b.den) + b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den := by
      rw [Int.add_mul, e1]
    rw [hmain, Int.add_assoc, e2, Int.add_zero]
  exact le_congr hcancel (qEq_refl _) h1

theorem sgn_mul (a b : RatQ) : sgn (mul a b) = sgn a * sgn b := by
  unfold sgn mul; dsimp only
  by_cases ha : 0 < a.num
  · by_cases hb : 0 < b.num
    · have h : 0 < a.num * b.num := Int.mul_pos ha hb
      simp [ha, hb, h]
    · by_cases hb' : b.num < 0
      · have h : a.num * b.num < 0 := by
          have : 0 < a.num * (-b.num) := Int.mul_pos ha (by omega)
          rw [Int.mul_neg] at this; omega
        have hnot : ¬ (0 < a.num * b.num) := by omega
        simp [ha, hb, hb', h, hnot]
      · have hb0 : b.num = 0 := by omega
        simp [ha, hb0]
  · by_cases ha' : a.num < 0
    · by_cases hb : 0 < b.num
      · have h : a.num * b.num < 0 := by
          have : 0 < (-a.num) * b.num := Int.mul_pos (by omega) hb
          rw [Int.neg_mul] at this; omega
        have hnot : ¬ (0 < a.num * b.num) := by omega
        simp [ha, ha', hb, h, hnot]
      · by_cases hb' : b.num < 0
        · have h : 0 < a.num * b.num := by
            have : 0 < (-a.num) * (-b.num) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
          simp [ha, ha', hb, hb', h]
        · have hb0 : b.num = 0 := by omega
          simp [ha, ha', hb0]
    · have ha0 : a.num = 0 := by omega
      simp [ha0]

def qSum : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (qSum xs)

theorem qSum_map_congr {α : Type u} (f g : α → RatQ) (L : List α)
    (h : ∀ x ∈ L, f x ≈ g x) :
    qSum (L.map f) ≈ qSum (L.map g) := by
  induction L with
  | nil => exact qEq_refl zero
  | cons x xs ih =>
    simp only [List.map_cons, qSum]
    exact add_congr (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem qSum_mul_left {α : Type u} (c : RatQ) (f : α → RatQ) (L : List α) :
    qSum (L.map (fun x => mul c (f x))) ≈ mul c (qSum (L.map f)) := by
  induction L with
  | nil =>
    simp only [List.map_nil, qSum]
    unfold qEq mul zero ofNat; dsimp only
    rw [ofNat_mul_eq, ofNat_zero_eq, ofNat_one_eq, Int.zero_mul, Int.mul_zero, Int.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, qSum]
    exact qEq_trans (add_congr (qEq_refl _) ih) (qEq_symm (mul_add c (f x) (qSum (xs.map f))))

theorem qSum_le_qSum {α : Type u} (f g : α → RatQ) (L : List α)
    (h : ∀ x ∈ L, f x ≤q g x) :
    qSum (L.map f) ≤q qSum (L.map g) := by
  induction L with
  | nil => exact le_refl zero
  | cons x xs ih =>
    simp only [List.map_cons, qSum]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem qSum_const {α : Type u} (c : RatQ) (L : List α) :
    qSum (L.map (fun _ => c)) ≈ mul (ofNat L.length) c := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.length_nil, qSum]
    unfold qEq mul zero ofNat; dsimp only
    rw [ofNat_mul_eq, ofNat_zero_eq, ofNat_one_eq, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, qSum]
    apply qEq_trans (add_congr (qEq_refl c) ih)
    unfold qEq add mul ofNat; dsimp only
    simp only [ofNat_mul_eq, ofNat_one_eq, Int.one_mul]
    have hlen : Int.ofNat (xs.length + 1) = 1 + Int.ofNat xs.length := by
      rw [ofNat_eq, ofNat_eq]; omega
    rw [hlen, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
    have e1 : Int.ofNat xs.length * c.num * Int.ofNat c.den * Int.ofNat c.den
            = Int.ofNat xs.length * c.num * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
    have e2 : c.num * Int.ofNat c.den * Int.ofNat c.den
            = c.num * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
    rw [e1, e2]

theorem abs_qSum_le {α : Type u} (f : α → RatQ) (L : List α) :
    abs (qSum (L.map f)) ≤q qSum (L.map (fun x => abs (f x))) := by
  induction L with
  | nil =>
    simp only [List.map_nil, qSum]
    unfold le abs zero ofNat; dsimp only; decide
  | cons x xs ih =>
    simp only [List.map_cons, qSum]
    exact le_trans (abs_add (f x) (qSum (xs.map f))) (add_le_add (le_refl _) ih)

end RatQ

/-! ## 2. Combinatorics: Binomial Coefficients & `sublistsLen` -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

@[simp] theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n (k + 1) + choose n k := rfl

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp [choose_succ_succ, choose_one_right n]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ]
    have hz : choose n (n + 1) = 0 := by
      clear choose_self
      have hlt : ∀ a b : Nat, a < b → choose a b = 0 := by
        intro a; induction a with
        | zero => intro b hb; cases b <;> first | omega | rfl
        | succ x ihx =>
          intro b hb; cases b with
          | zero => omega
          | succ y => rw [choose_succ_succ, ihx (y + 1) (by omega), ihx y (by omega)]
      exact hlt n (n + 1) (by omega)
    rw [hz, choose_self n]

theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | n, 0, _ => by simp
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose_succ_succ]
    have ih : 0 < choose n k := choose_pos (by omega)
    omega

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | n, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose_succ_succ]
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem k_mul_choose : ∀ (n k : Nat),
    1 ≤ k → k ≤ n → k * choose n k = (n - k + 1) * choose n (k - 1)
  | 0, k, _, hkn => by omega
  | n + 1, 1, _, _ => by
    simp [choose_one_right]
  | n + 1, k + 2, _, hkn => by
    have ih1 := k_mul_choose n (k + 1) (by omega) (by omega)
    by_cases hle : k + 2 ≤ n
    · have ih2 := k_mul_choose n (k + 2) (by omega) hle
      simp only [choose_succ_succ]
      rw [Nat.mul_add]
      have h1 : (k + 2) * choose n (k + 1) = (k + 1) * choose n (k + 1) + choose n (k + 1) := by
        calc
          (k + 2) * choose n (k + 1) = ((k + 1) + 1) * choose n (k + 1) := rfl
          _ = (k + 1) * choose n (k + 1) + 1 * choose n (k + 1) := Nat.add_mul _ _ _
          _ = (k + 1) * choose n (k + 1) + choose n (k + 1) := by rw [Nat.one_mul]
      rw [ih2, h1, ih1]
      have a1 : n - (k + 2) + 1 + 1 = n - k := by omega
      have a2 : n - (k + 1) + 1 = n - k := by omega
      have a3 : n + 1 - (k + 2) + 1 = n - k := by omega
      have a4 : k + 2 - 1 = k + 1 := by omega
      have a5 : k + 1 - 1 = k := by omega
      rw [a2, a3, a4, a5, choose_succ_succ, Nat.mul_add]
      have hcomb : (n - (k + 2) + 1) * choose n (k + 1) + choose n (k + 1) = (n - k) * choose n (k + 1) := by
        calc
          (n - (k + 2) + 1) * choose n (k + 1) + choose n (k + 1)
              = (n - (k + 2) + 1) * choose n (k + 1) + 1 * choose n (k + 1) := by rw [Nat.one_mul]
          _   = (n - (k + 2) + 1 + 1) * choose n (k + 1) := (Nat.add_mul _ _ _).symm
          _   = (n - k) * choose n (k + 1) := by rw [a1]
      omega
    · have heq : n = k + 1 := by omega
      subst heq
      have h1 : k + 1 + 1 - (k + 2) + 1 = 1 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      rw [h1, h2, Nat.one_mul, choose_succ_succ, choose_eq_zero_of_lt (by omega : k + 1 < k + 2),
          Nat.zero_add, choose_self (k + 1), choose_succ_succ, choose_self (k + 1)]
      have h3 : k + 1 - (k + 1) + 1 = 1 := by omega
      have h4 : k + 1 - 1 = k := by omega
      rw [h3, h4, Nat.one_mul, choose_self (k + 1), Nat.mul_one] at ih1
      omega

def sublistsLen {α : Type u} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsLen k xs).map (x :: ·) ++ sublistsLen (k + 1) xs

theorem sublistsLen_length {α : Type u} : ∀ (k : Nat) (L : List α),
    (sublistsLen k L).length = choose L.length k
  | 0, L => by cases L <;> rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
    simp only [sublistsLen, List.length_append, List.length_map, List.length_cons, choose_succ_succ]
    rw [sublistsLen_length k xs, sublistsLen_length (k + 1) xs, Nat.add_comm]

theorem mem_sublistsLen_length {α : Type u} : ∀ {k : Nat} {L A : List α},
    A ∈ sublistsLen k L → A.length = k
  | 0, _, A, h => by
    simp only [sublistsLen, List.mem_singleton] at h
    rw [h]; rfl
  | _ + 1, [], _, h => by simp [sublistsLen] at h
  | k + 1, x :: xs, A, h => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨B, hB, rfl⟩
      simp [mem_sublistsLen_length hB]
    | inr h2 =>
      exact mem_sublistsLen_length h2

theorem mem_sublistsLen_subset {α : Type u} : ∀ {k : Nat} {L A : List α} {e : α},
    A ∈ sublistsLen k L → e ∈ A → e ∈ L
  | 0, _, A, e, h, he => by
    simp only [sublistsLen, List.mem_singleton] at h
    rw [h] at he; simp at he
  | _ + 1, [], _, _, h, _ => by simp [sublistsLen] at h
  | k + 1, x :: xs, A, e, h, he => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨B, hB, rfl⟩
      simp only [List.mem_cons] at he ⊢
      cases he with
      | inl heq => exact Or.inl heq
      | inr hB' => exact Or.inr (mem_sublistsLen_subset hB hB')
    | inr h2 =>
      simp only [List.mem_cons]
      exact Or.inr (mem_sublistsLen_subset h2 he)

theorem mem_sublistsLen_nodup {α : Type u} : ∀ {k : Nat} {L A : List α},
    L.Nodup → A ∈ sublistsLen k L → A.Nodup
  | 0, _, A, _, h => by
    simp only [sublistsLen, List.mem_singleton] at h
    rw [h]; exact List.nodup_nil
  | _ + 1, [], _, _, h => by simp [sublistsLen] at h
  | k + 1, x :: xs, A, hnd, h => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨B, hB, rfl⟩
      apply List.nodup_cons.mpr
      refine ⟨fun hx => hnd'.1 (mem_sublistsLen_subset hB hx), mem_sublistsLen_nodup hnd'.2 hB⟩
    | inr h2 =>
      exact mem_sublistsLen_nodup hnd'.2 h2

theorem erase_mem_sublistsLen {α : Type u} [DecidableEq α] :
    ∀ {k : Nat} {L A : List α} {e : α},
      L.Nodup → A ∈ sublistsLen (k + 1) L → e ∈ A → A.erase e ∈ sublistsLen k L
  | k, [], A, e, _, h, _ => by simp [sublistsLen] at h
  | k, x :: xs, A, e, hnd, h, he => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨B, hB, rfl⟩
      simp only [List.mem_cons] at he
      cases he with
      | inl heq =>
        subst heq
        simp only [List.erase_cons_head]
        cases k with
        | zero =>
          have hB0 : B = [] := List.eq_nil_of_length_eq_zero (mem_sublistsLen_length hB)
          rw [hB0]; simp [sublistsLen]
        | succ k' =>
          simp only [sublistsLen, List.mem_append]
          exact Or.inr hB
      | inr hB' =>
        have hxne : x ≠ e := fun hxe => hnd'.1 (hxe ▸ mem_sublistsLen_subset hB hB')
        have hbeq : ¬((x == e) = true) := by simp [hxne]
        have her : (x :: B).erase e = x :: B.erase e := List.erase_cons_tail hbeq
        rw [her]
        cases k with
        | zero =>
          have hlen : B.length = 0 := mem_sublistsLen_length hB
          have hB0 : B = [] := List.eq_nil_of_length_eq_zero hlen
          rw [hB0] at hB'; simp at hB'
        | succ k' =>
          simp only [sublistsLen, List.mem_append, List.mem_map]
          exact Or.inl ⟨B.erase e, erase_mem_sublistsLen hnd'.2 hB hB', rfl⟩
    | inr h2 =>
      cases k with
      | zero =>
        have hlen := mem_sublistsLen_length h2
        cases A with
        | nil => simp at hlen
        | cons a as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
          subst has
          simp only [List.mem_singleton] at he
          subst he
          simp [sublistsLen]
      | succ k' =>
        simp only [sublistsLen, List.mem_append]
        exact Or.inr (erase_mem_sublistsLen hnd'.2 h2 he)

theorem mem_sublistsLen_erase_uniq {α : Type u} [DecidableEq α] :
    ∀ {k : Nat} {L A₁ A₂ : List α} {e : α},
      L.Nodup → A₁ ∈ sublistsLen k L → A₂ ∈ sublistsLen k L →
      e ∈ A₁ → e ∈ A₂ → A₁.erase e = A₂.erase e → A₁ = A₂
  | 0, _, A₁, A₂, e, _, h1, _, he1, _, _ => by
    simp [sublistsLen] at h1; rw [h1] at he1; simp at he1
  | _ + 1, [], A₁, _, _, _, h1, _, _, _, _ => by simp [sublistsLen] at h1
  | k + 1, x :: xs, A₁, A₂, e, hnd, h1, h2, he1, he2, her => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [sublistsLen, List.mem_append, List.mem_map] at h1 h2
    cases h1 with
    | inl ha1 =>
      rcases ha1 with ⟨B₁, hB1, rfl⟩
      cases h2 with
      | inl ha2 =>
        rcases ha2 with ⟨B₂, hB2, rfl⟩
        by_cases hxe : x = e
        · subst hxe
          simp only [List.erase_cons_head] at her
          rw [her]
        · have hB1' : e ∈ B₁ := by simp [List.mem_cons] at he1; exact he1.resolve_left (Ne.symm hxe)
          have hB2' : e ∈ B₂ := by simp [List.mem_cons] at he2; exact he2.resolve_left (Ne.symm hxe)
          have hbeq : ¬((x == e) = true) := by simp [hxe]
          have her' : x :: B₁.erase e = x :: B₂.erase e := by
            rw [List.erase_cons_tail hbeq, List.erase_cons_tail hbeq] at her
            exact her
          injection her' with _ hBeq
          rw [mem_sublistsLen_erase_uniq hnd'.2 hB1 hB2 hB1' hB2' hBeq]
      | inr hb2 =>
        have hx2 : x ∉ A₂ := fun hx => hnd'.1 (mem_sublistsLen_subset hb2 hx)
        by_cases hxe : x = e
        · subst hxe
          exact absurd he2 hx2
        · have hbeq : ¬((x == e) = true) := by simp [hxe]
          have her1 : (x :: B₁).erase e = x :: B₁.erase e := List.erase_cons_tail hbeq
          rw [her1] at her
          have hxmem : x ∈ A₂.erase e := by rw [← her]; simp
          exact absurd (List.mem_of_mem_erase hxmem) hx2
    | inr hb1 =>
      have hx1 : x ∉ A₁ := fun hx => hnd'.1 (mem_sublistsLen_subset hb1 hx)
      cases h2 with
      | inl ha2 =>
        rcases ha2 with ⟨B₂, hB2, rfl⟩
        by_cases hxe : x = e
        · subst hxe; exact absurd he1 hx1
        · have hbeq : ¬((x == e) = true) := by simp [hxe]
          have her2 : (x :: B₂).erase e = x :: B₂.erase e := List.erase_cons_tail hbeq
          rw [her2] at her
          have hxmem : x ∈ A₁.erase e := by rw [her]; simp
          exact absurd (List.mem_of_mem_erase hxmem) hx1
      | inr hb2 =>
        exact mem_sublistsLen_erase_uniq hnd'.2 hb1 hb2 he1 he2 her

/-! ## 3. Simple Graphs, Connected Components, and Leaf-Stripping -/

abbrev Edge := Nat × Nat

structure SimpleGraph where
  n : Nat
  edges : List Edge
  edges_valid : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 < e.2
  edges_nodup : edges.Nodup

inductive Reach (es : List Edge) : Nat → Nat → Prop
  | refl (u : Nat) : Reach es u u
  | step {u v w : Nat} : ((u, v) ∈ es ∨ (v, u) ∈ es) → Reach es v w → Reach es u w

theorem reach_trans {es : List Edge} {u v w : Nat}
    (h1 : Reach es u v) (h2 : Reach es v w) : Reach es u w := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact Reach.step he (ih h2)

theorem reach_symm {es : List Edge} {u v : Nat} (h : Reach es u v) : Reach es v u := by
  induction h with
  | refl x => exact Reach.refl x
  | step he _ ih =>
    have he' : (_ , _) ∈ es ∨ (_, _) ∈ es := Or.symm he
    exact reach_trans ih (Reach.step he' (Reach.refl _))

theorem reach_mono {es₁ es₂ : List Edge} (hsub : ∀ e ∈ es₁, e ∈ es₂)
    {u v : Nat} (h : Reach es₁ u v) : Reach es₂ u v := by
  induction h with
  | refl x => exact Reach.refl x
  | step he _ ih =>
    exact Reach.step (he.elim (fun h1 => Or.inl (hsub _ h1)) (fun h2 => Or.inr (hsub _ h2))) ih

def reachK : Nat → List Edge → Nat → Nat → Bool
  | 0, _, u, v => u == v
  | t + 1, es, u, v =>
    reachK t es u v ||
    es.any (fun e => (e.1 == u && reachK t es e.2 v) || (e.2 == u && reachK t es e.1 v))

theorem reachK_sound : ∀ (t : Nat) (es : List Edge) (u v : Nat),
    reachK t es u v = true → Reach es u v
  | 0, es, u, v, h => by
    simp only [reachK, beq_iff_eq] at h
    rw [h]; exact Reach.refl v
  | t + 1, es, u, v, h => by
    simp only [reachK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    cases h with
    | inl h1 => exact reachK_sound t es u v h1
    | inr h2 =>
      rcases h2 with ⟨⟨a, b⟩, he, hcase⟩
      cases hcase with
      | inl hleft =>
        rcases hleft with ⟨rfl, hr⟩
        exact Reach.step (Or.inl he) (reachK_sound t es b v hr)
      | inr hright =>
        rcases hright with ⟨rfl, hr⟩
        exact Reach.step (Or.inr he) (reachK_sound t es a v hr)

theorem reachK_mono_step : ∀ (t : Nat) (es : List Edge) (u v : Nat),
    reachK t es u v = true → reachK (t + 1) es u v = true := by
  intro t es u v h
  simp [reachK, h]

theorem reachK_le : ∀ {t₁ t₂ : Nat} (es : List Edge) (u v : Nat),
    t₁ ≤ t₂ → reachK t₁ es u v = true → reachK t₂ es u v = true := by
  intro t₁ t₂ es u v hle h
  induction hle with
  | refl => exact h
  | step _ ih => exact reachK_mono_step _ es u v ih

theorem reach_imp_exists_reachK {es : List Edge} {u v : Nat} (h : Reach es u v) :
    ∃ t, reachK t es u v = true := by
  induction h with
  | refl x => exact ⟨0, by simp [reachK]⟩
  | step he hr ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t + 1, ?_⟩
    simp only [reachK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine Or.inr ?_
    cases he with
    | inl h1 => exact ⟨(_, _), h1, Or.inl ⟨rfl, ht⟩⟩
    | inr h2 => exact ⟨(_, _), h2, Or.inr ⟨rfl, ht⟩⟩

-- Bounded-length path compression: any Reach in graph on < n vertices needs at most n steps
inductive ReachLen (es : List Edge) : Nat → Nat → Nat → Prop
  | refl (u : Nat) : ReachLen es 0 u u
  | step {k u v w : Nat} : ((u, v) ∈ es ∨ (v, u) ∈ es) → ReachLen es k v w → ReachLen es (k + 1) u w

theorem reachLen_of_reach {es : List Edge} {u v : Nat} (h : Reach es u v) :
    ∃ k, ReachLen es k u v := by
  induction h with
  | refl x => exact ⟨0, ReachLen.refl x⟩
  | step he _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, ReachLen.step he hk⟩

theorem reachLen_imp_reachK : ∀ {k : Nat} {es : List Edge} {u v : Nat},
    ReachLen es k u v → reachK k es u v = true
  | 0, _, u, _, ReachLen.refl _ => by simp [reachK]
  | k + 1, es, u, v, ReachLen.step he hr => by
    have ih := reachLen_imp_reachK hr
    simp only [reachK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine Or.inr ?_
    cases he with
    | inl h1 => exact ⟨(_, _), h1, Or.inl ⟨rfl, ih⟩⟩
    | inr h2 => exact ⟨(_, _), h2, Or.inr ⟨rfl, ih⟩⟩

theorem reachLen_verts_lt {n : Nat} {es : List Edge}
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ {k u v : Nat}, u < n → ReachLen es k u v → ∃ L : List Nat, L.length = k + 1 ∧ L.head? = some u ∧ L.getLast? = some v ∧ (∀ x ∈ L, x < n) := by
  intro k u v hu hr
  induction hr with
  | refl x => exact ⟨[x], rfl, rfl, rfl, fun y hy => by simp at hy; rw [hy]; exact hu⟩
  | @step k a b c he hr' ih =>
    have hb : b < n := by
      cases he with
      | inl h1 => exact (hvalid _ h1).2
      | inr h2 => exact (hvalid _ h2).1
    rcases ih hb with ⟨L, hlen, hhead, hlast, hlt⟩
    refine ⟨a :: L, by simp [hlen], rfl, ?_, ?_⟩
    · cases L with
      | nil => simp at hlen
      | cons z zs => simp [List.getLast?] at hlast ⊢; exact hlast
    · intro x hx
      simp only [List.mem_cons] at hx
      exact hx.elim (fun h => h ▸ hu) (hlt x)

-- To keep the proof of `Reach es u v → reachK n es u v = true` ultra short:
-- Prove directly on a path list `P : List Nat` by induction on `P.length`!
def isWalk (es : List Edge) : List Nat → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => ((u, v) ∈ es ∨ (v, u) ∈ es) ∧ isWalk es (v :: rest)

theorem reach_iff_walk {es : List Edge} {u v : Nat} :
    Reach es u v ↔ ∃ P : List Nat, isWalk es P ∧ P.head? = some u ∧ P.getLast? = some v := by
  constructor
  · intro h
    induction h with
    | refl x => exact ⟨[x], trivial, rfl, rfl⟩
    | @step a b c he hr ih =>
      rcases ih with ⟨P, hw, hh, hl⟩
      cases P with
      | nil => simp at hh
      | cons x xs =>
        simp only [List.head?, Option.some.injEq] at hh
        rcases hh with rfl
        refine ⟨a :: x :: xs, ⟨he, hw⟩, rfl, ?_⟩
        simp only [List.getLast?] at hl ⊢
        exact hl
  · rintro ⟨P, hw, hh, hl⟩
    induction P generalizing u with
    | nil => simp at hh
    | cons x xs ih =>
      simp only [List.head?, Option.some.injEq] at hh
      rcases hh with rfl
      cases xs with
      | nil =>
        simp only [List.getLast?, Option.some.injEq] at hl
        rcases hl with rfl
        exact Reach.refl x
      | cons y ys =>
        simp only [isWalk] at hw
        simp only [List.getLast?] at hl
        exact Reach.step hw.1 (ih hw.2 rfl hl)

theorem walk_split_at {es : List Edge} : ∀ {P : List Nat} {x : Nat},
    isWalk es P → x ∈ P →
    ∃ Q : List Nat, isWalk es Q ∧ Q.head? = some x ∧ Q.getLast? = P.getLast? ∧ Q.length ≤ P.length ∧ (∀ y ∈ Q, y ∈ P)
  | [], _, hw, _ => False.elim hw
  | [a], x, _, hx => by
    simp only [List.mem_singleton] at hx
    rcases hx with rfl
    exact ⟨[x], trivial, rfl, rfl, Nat.le_refl 1, fun y hy => hy⟩
  | a :: b :: rest, x, hw, hx => by
    simp only [List.mem_cons] at hx
    cases hx with
    | inl hxa =>
      rcases hxa with rfl
      exact ⟨x :: b :: rest, hw, rfl, rfl, Nat.le_refl _, fun y hy => hy⟩
    | inr hmem =>
      have hmem' : x ∈ b :: rest := by simp only [List.mem_cons]; exact hmem
      rcases walk_split_at hw.2 hmem' with ⟨Q, hQw, hQh, hQl, hQlen, hQsub⟩
      refine ⟨Q, hQw, hQh, ?_, Nat.le_trans hQlen (by simp), fun y hy => List.mem_cons_of_mem a (hQsub y hy)⟩
      simp only [List.getLast?] at hQl ⊢
      exact hQl

theorem walk_short {n : Nat} {es : List Edge} (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ {P : List Nat} {u v : Nat},
      isWalk es P → P.head? = some u → P.getLast? = some v → u < n →
      ∃ Q : List Nat, isWalk es Q ∧ Q.head? = some u ∧ Q.getLast? = some v ∧ Q.Nodup ∧ (∀ x ∈ Q, x < n) := by
  have hstrong : ∀ m : Nat, ∀ P : List Nat, P.length ≤ m → ∀ {u v : Nat},
      isWalk es P → P.head? = some u → P.getLast? = some v → u < n →
      ∃ Q : List Nat, isWalk es Q ∧ Q.head? = some u ∧ Q.getLast? = some v ∧ Q.Nodup ∧ (∀ x ∈ Q, x < n) ∧ (∀ x ∈ Q, x ∈ P) := by
    intro m
    induction m with
    | zero =>
      intro P hlen _ _ hw _ _ _
      cases P with
      | nil => exact False.elim hw
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro P hlen u v hw hh hl hu
      cases P with
      | nil => exact False.elim hw
      | cons a xs =>
        simp only [List.head?, Option.some.injEq] at hh
        rcases hh with rfl
        cases xs with
        | nil =>
          simp only [List.getLast?, Option.some.injEq] at hl
          rcases hl with rfl
          exact ⟨[a], trivial, rfl, rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
                 fun y hy => by simp at hy; exact hy ▸ hu, fun y hy => hy⟩
        | cons b ys =>
          have hb : b < n := by
            cases hw.1 with
            | inl h1 => exact (hvalid _ h1).2
            | inr h2 => exact (hvalid _ h2).1
          by_cases had : a ∈ b :: ys
          · rcases walk_split_at hw.2 had with ⟨Q, hQw, hQh, hQl, hQlen, hQsub⟩
            have hQl' : Q.getLast? = some v := by
              simp only [List.getLast?] at hl hQl ⊢; rw [hQl]; exact hl
            have hlen_sub : (b :: ys).length ≤ m := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hQlen' : Q.length ≤ m := Nat.le_trans hQlen hlen_sub
            rcases ih Q hQlen' hQw hQh hQl' hu with ⟨R, hRw, hRh, hRl, hRnd, hRlt, hRsub⟩
            exact ⟨R, hRw, hRh, hRl, hRnd, hRlt, fun y hy => List.mem_cons_of_mem a (hQsub y (hRsub y hy))⟩
          · have hsublen : (b :: ys).length ≤ m := by simp only [List.length_cons] at hlen ⊢; omega
            have hl' : (b :: ys).getLast? = some v := hl
            rcases ih (b :: ys) hsublen hw.2 rfl hl' hb with ⟨Q', hQ'w, hQ'h, hQ'l, hQ'nd, hQ'lt, hQ'sub⟩
            cases Q' with
            | nil => simp at hQ'h
            | cons q qs =>
              simp only [List.head?, Option.some.injEq] at hQ'h
              rcases hQ'h with rfl
              have hnot : a ∉ q :: qs := fun hmem => had (hQ'sub a hmem)
              refine ⟨a :: q :: qs, ⟨hw.1, hQ'w⟩, rfl, ?_, List.nodup_cons.mpr ⟨hnot, hQ'nd⟩, ?_, ?_⟩
              · simp only [List.getLast?] at hQ'l ⊢; exact hQ'l
              · intro x hx
                cases hx with
                | head => exact hu
                | tail _ hmem => exact hQ'lt x hmem
              · intro x hx
                cases hx with
                | head => exact List.mem_cons_self
                | tail _ hmem => exact List.mem_cons_of_mem a (hQ'sub x hmem)
  intro P u v hw hh hl hu
  rcases hstrong P.length P (Nat.le_refl _) hw hh hl hu with ⟨Q, hQw, hQh, hQl, hQnd, hQlt, _⟩
  exact ⟨Q, hQw, hQh, hQl, hQnd, hQlt⟩

theorem nodup_lt_length_le : ∀ (n : Nat) (L : List Nat),
    L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, L, _, hlt => by
    cases L with
    | nil => exact Nat.le_refl 0
    | cons x _ => have := hlt x (by simp); omega
  | n + 1, L, hnd, hlt => by
    by_cases hn : n ∈ L
    · have hnd' : (L.erase n).Nodup := List.Nodup.erase n hnd
      have hlt' : ∀ x ∈ L.erase n, x < n := by
        intro x hx
        have hmem := List.mem_of_mem_erase hx
        have hne : x ≠ n := by
          intro hxe; subst hxe
          exact (List.Nodup.not_mem_erase hnd) hx
        have := hlt x hmem; omega
      have ih := nodup_lt_length_le n (L.erase n) hnd' hlt'
      have hlen : (L.erase n).length + 1 = L.length := by
        rw [List.length_erase_of_mem hn]
        have : 0 < L.length := List.length_pos_of_mem hn
        omega
      omega
    · have hlt' : ∀ x ∈ L, x < n := by
        intro x hx
        have hne : x ≠ n := fun hxe => hn (hxe ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (nodup_lt_length_le n L hnd hlt') (Nat.le_succ n)

theorem walk_imp_reachLen {es : List Edge} : ∀ {Q : List Nat} {u v : Nat},
    isWalk es Q → Q.head? = some u → Q.getLast? = some v →
    ReachLen es (Q.length - 1) u v
  | [], _, _, hw, _, _ => False.elim hw
  | [a], u, v, _, hh, hl => by
    simp only [List.head?, Option.some.injEq] at hh
    simp only [List.getLast?, Option.some.injEq] at hl
    rcases hh with rfl; rcases hl with rfl
    exact ReachLen.refl a
  | a :: b :: rest, u, v, hw, hh, hl => by
    simp only [List.head?, Option.some.injEq] at hh
    rcases hh with rfl
    have ih := walk_imp_reachLen hw.2 rfl hl
    have hlen : (a :: b :: rest).length - 1 = ((b :: rest).length - 1) + 1 := by simp
    rw [hlen]
    exact ReachLen.step hw.1 ih

def reachB (n : Nat) (es : List Edge) (u v : Nat) : Bool :=
  reachK n es u v

theorem reachB_iff_reach {n : Nat} {es : List Edge}
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : Nat} (hu : u < n) :
    reachB n es u v = true ↔ Reach es u v := by
  constructor
  · intro h
    exact reachK_sound n es u v h
  · intro h
    rcases reach_iff_walk.mp h with ⟨P, hw, hh, hl⟩
    rcases walk_short hvalid hw hh hl hu with ⟨Q, hQw, hQh, hQl, hQnd, hQlt⟩
    have hQlen : Q.length ≤ n := nodup_lt_length_le n Q hQnd hQlt
    have hrl := walk_imp_reachLen hQw hQh hQl
    have hrk := reachLen_imp_reachK hrl
    exact reachK_le es u v (by omega) hrk

def isRep (n : Nat) (es : List Edge) (i : Nat) : Bool :=
  !(List.range i).any (fun j => reachB n es i j)

def compCount (n : Nat) (es : List Edge) : Nat :=
  ((List.range n).filter (isRep n es)).length

theorem isRep_iff {n : Nat} {es : List Edge}
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : Nat} (hi : i < n) :
    isRep n es i = true ↔ ∀ j : Nat, j < i → ¬ Reach es i j := by
  unfold isRep
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range]
  constructor
  · intro h j hj hr
    apply h
    exact ⟨j, hj, (reachB_iff_reach hvalid hi).mpr hr⟩
  · rintro h ⟨j, hj, hb⟩
    exact h j hj ((reachB_iff_reach hvalid hi).mp hb)

theorem compCount_nil (n : Nat) : compCount n [] = n := by
  unfold compCount
  have hfilter : (List.range n).filter (isRep n []) = List.range n := by
    apply List.filter_eq_self.mpr
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    apply (isRep_iff (n := n) (es := []) (fun _ h => by simp at h) hi').mpr
    intro j hj hr
    cases hr with
    | refl => omega
    | step he _ => simp at he
  rw [hfilter, List.length_range]

theorem compCount_congr {n : Nat} {es₁ es₂ : List Edge}
    (hv1 : ∀ e ∈ es₁, e.1 < n ∧ e.2 < n)
    (hv2 : ∀ e ∈ es₂, e.1 < n ∧ e.2 < n)
    (heq : ∀ u < n, ∀ v < n, Reach es₁ u v ↔ Reach es₂ u v) :
    compCount n es₁ = compCount n es₂ := by
  unfold compCount
  congr 1
  apply List.filter_congr
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  rw [Bool.eq_iff_iff, isRep_iff hv1 hi', isRep_iff hv2 hi']
  constructor
  · intro h j hj hr2; exact h j hj ((heq i hi' j (by omega)).mpr hr2)
  · intro h j hj hr1; exact h j hj ((heq i hi' j (by omega)).mp hr1)

theorem filter_length_le_of_imp {α : Type u} (p q : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem compCount_le_of_reach_imp {n : Nat} {es₁ es₂ : List Edge}
    (hv1 : ∀ e ∈ es₁, e.1 < n ∧ e.2 < n)
    (hv2 : ∀ e ∈ es₂, e.1 < n ∧ e.2 < n)
    (himp : ∀ u < n, ∀ v < n, Reach es₁ u v → Reach es₂ u v) :
    compCount n es₂ ≤ compCount n es₁ := by
  unfold compCount
  apply filter_length_le_of_imp
  intro i hi h2
  have hi' : i < n := List.mem_range.mp hi
  rw [isRep_iff hv1 hi']
  rw [isRep_iff hv2 hi'] at h2
  intro j hj h1
  exact h2 j hj (himp i hi' j (by omega) h1)

theorem compCount_le_of_subset {n : Nat} {es₁ es₂ : List Edge}
    (hv1 : ∀ e ∈ es₁, e.1 < n ∧ e.2 < n)
    (hv2 : ∀ e ∈ es₂, e.1 < n ∧ e.2 < n)
    (hsub : ∀ e ∈ es₁, e ∈ es₂) :
    compCount n es₂ ≤ compCount n es₁ :=
  compCount_le_of_reach_imp hv1 hv2 (fun _ _ _ _ h => reach_mono hsub h)

theorem compCount_le_n {n : Nat} {es : List Edge} : compCount n es ≤ n := by
  unfold compCount
  exact Nat.le_trans (List.length_filter_le (isRep n es) (List.range n)) (by rw [List.length_range]; exact Nat.le_refl n)

/-! ### Edge Addition, Component-Count Bounds, and Leaf-Stripping -/

theorem reach_cons_iff {es : List Edge} {u v a b : Nat} :
    Reach ((u, v) :: es) a b ↔
      Reach es a b ∨ (Reach es a u ∧ Reach es v b) ∨ (Reach es a v ∧ Reach es u b) := by
  constructor
  · intro h
    induction h with
    | refl x => exact Or.inl (Reach.refl x)
    | @step x y z he _ ih =>
      have hstep : (x = u ∧ y = v) ∨ (y = u ∧ x = v) ∨ ((x, y) ∈ es ∨ (y, x) ∈ es) := by
        cases he with
        | inl h1 =>
          simp only [List.mem_cons] at h1
          cases h1 with
          | inl heq => injection heq with hx hy; exact Or.inl ⟨hx, hy⟩
          | inr hes => exact Or.inr (Or.inr (Or.inl hes))
        | inr h2 =>
          simp only [List.mem_cons] at h2
          cases h2 with
          | inl heq => injection heq with hy hx; exact Or.inr (Or.inl ⟨hy, hx⟩)
          | inr hes => exact Or.inr (Or.inr (Or.inr hes))
      cases hstep with
      | inl huv =>
        rcases huv with ⟨hx, hy⟩
        subst hx; subst hy
        cases ih with
        | inl h1 => exact Or.inr (Or.inl ⟨Reach.refl x, h1⟩)
        | inr h2 =>
          cases h2 with
          | inl hvu => exact Or.inr (Or.inl ⟨Reach.refl x, hvu.2⟩)
          | inr hvv => exact Or.inl (reach_trans (Reach.refl x) hvv.2)
      | inr hrest =>
        cases hrest with
        | inl hvu =>
          rcases hvu with ⟨hy, hx⟩
          subst hy; subst hx
          cases ih with
          | inl h1 => exact Or.inr (Or.inr ⟨Reach.refl x, h1⟩)
          | inr h2 =>
            cases h2 with
            | inl huu => exact Or.inl huu.2
            | inr huv => exact Or.inr (Or.inr ⟨Reach.refl x, huv.2⟩)
        | inr hes =>
          cases ih with
          | inl h1 => exact Or.inl (Reach.step hes h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact Or.inr (Or.inl ⟨Reach.step hes h3.1, h3.2⟩)
            | inr h4 => exact Or.inr (Or.inr ⟨Reach.step hes h4.1, h4.2⟩)
  · intro h
    have hsub : ∀ e ∈ es, e ∈ (u, v) :: es := fun e he => List.mem_cons_of_mem _ he
    have huv : Reach ((u, v) :: es) u v := Reach.step (Or.inl List.mem_cons_self) (Reach.refl v)
    have hvu : Reach ((u, v) :: es) v u := reach_symm huv
    cases h with
    | inl h1 => exact reach_mono hsub h1
    | inr h2 =>
      cases h2 with
      | inl h3 => exact reach_trans (reach_mono hsub h3.1) (reach_trans huv (reach_mono hsub h3.2))
      | inr h4 => exact reach_trans (reach_mono hsub h4.1) (reach_trans hvu (reach_mono hsub h4.2))

theorem exists_rep_of_lt {n : Nat} {es : List Edge} (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ i : Nat, i < n → ∃ r : Nat, r < n ∧ Reach es i r ∧ isRep n es r = true := by
  intro i
  have hstrong : ∀ m : Nat, ∀ i : Nat, i ≤ m → i < n →
      ∃ r : Nat, r < n ∧ Reach es i r ∧ isRep n es r = true := by
    intro m
    induction m with
    | zero =>
      intro i him hin
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨0, hin, Reach.refl 0, ?_⟩
      exact (isRep_iff hv hin).mpr (fun j hj _ => by omega)
    | succ m ih =>
      intro i him hin
      by_cases hrep : isRep n es i = true
      · exact ⟨i, hin, Reach.refl i, hrep⟩
      · have hex : ∃ j : Nat, j < i ∧ reachB n es i j = true := by
          unfold isRep at hrep
          have hfalse : (List.range i).any (fun j => reachB n es i j) = true := by
            cases h : (List.range i).any (fun j => reachB n es i j) <;> simp_all
          rcases List.any_eq_true.mp hfalse with ⟨j, hjmem, hjreach⟩
          exact ⟨j, List.mem_range.mp hjmem, hjreach⟩
        rcases hex with ⟨j, hjlt, hjreach⟩
        have hr : Reach es i j := (reachB_iff_reach hv hin).mp hjreach
        rcases ih j (by omega) (by omega) with ⟨r, hrlt, hjr, hrrep⟩
        exact ⟨r, hrlt, reach_trans hr hjr, hrrep⟩
  exact fun hin => hstrong i i (Nat.le_refl _) hin

theorem eq_of_isRep_of_reach {n : Nat} {es : List Edge}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {r₁ r₂ : Nat}
    (h1 : r₁ < n) (h2 : r₂ < n)
    (rep1 : isRep n es r₁ = true) (rep2 : isRep n es r₂ = true)
    (hr : Reach es r₁ r₂) : r₁ = r₂ := by
  by_cases hlt : r₁ < r₂
  · exact absurd (reach_symm hr) ((isRep_iff hv h2).mp rep2 r₁ hlt)
  · by_cases hgt : r₂ < r₁
    · exact absurd hr ((isRep_iff hv h1).mp rep1 r₂ hgt)
    · omega

theorem le_of_isRep_of_reach {n : Nat} {es : List Edge}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {r j : Nat}
    (hrn : r < n) (rep : isRep n es r = true) (hr : Reach es r j) : r ≤ j := by
  by_cases hlt : j < r
  · exact absurd hr ((isRep_iff hv hrn).mp rep j hlt)
  · omega

theorem filter_length_cons_drop_one {α : Type u} [DecidableEq α]
    (p q : α → Bool) (r : α) (L : List α)
    (hnd : L.Nodup) (hr : r ∈ L)
    (hp : p r = true) (hq : q r = false)
    (heq : ∀ x ∈ L, x ≠ r → p x = q x) :
    (L.filter p).length = (L.filter q).length + 1 := by
  induction L with
  | nil => simp at hr
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.mem_cons] at hr
    simp only [List.filter_cons]
    cases hr with
    | inl har =>
      subst har
      have hfil : as.filter p = as.filter q := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ r := fun hxr => hnd'.1 (hxr ▸ hx)
        exact heq x (List.mem_cons_of_mem r hx) hne
      rw [hp, hq, hfil]
      simp
    | inr hras =>
      have har : a ≠ r := fun h => hnd'.1 (h ▸ hras)
      have haeq := heq a List.mem_cons_self har
      have ih' := ih hnd'.2 hras (fun x hx hne => heq x (List.mem_cons_of_mem a hx) hne)
      rw [haeq]
      cases hqa : q a <;> simp [ih']

theorem compCount_cons_of_reach {n : Nat} {es : List Edge} {u v : Nat}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hu : u < n) (hvn : v < n)
    (huv : Reach es u v) :
    compCount n ((u, v) :: es) = compCount n es := by
  have hv' : ∀ e ∈ (u, v) :: es, e.1 < n ∧ e.2 < n := by
    intro e he; simp only [List.mem_cons] at he
    exact he.elim (fun h => h ▸ ⟨hu, hvn⟩) (hv e)
  apply compCount_congr hv' hv
  intro a _ b _
  rw [reach_cons_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1
    | inr h2 =>
      cases h2 with
      | inl h3 => exact reach_trans h3.1 (reach_trans huv h3.2)
      | inr h4 => exact reach_trans h4.1 (reach_trans (reach_symm huv) h4.2)
  · exact Or.inl

theorem compCount_cons_of_not_reach {n : Nat} {es : List Edge} {u v : Nat}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hu : u < n) (hvn : v < n)
    (hnot : ¬ Reach es u v) :
    compCount n ((u, v) :: es) + 1 = compCount n es := by
  have hv' : ∀ e ∈ (u, v) :: es, e.1 < n ∧ e.2 < n := by
    intro e he; simp only [List.mem_cons] at he
    exact he.elim (fun h => h ▸ ⟨hu, hvn⟩) (hv e)
  rcases exists_rep_of_lt hv u hu with ⟨ru, hrun, huru, hrep_u⟩
  rcases exists_rep_of_lt hv v hvn with ⟨rv, hrvn, hvrv, hrep_v⟩
  have hunev : ru ≠ rv := by
    intro heq; subst heq
    exact hnot (reach_trans huru (reach_symm hvrv))
  let rmax := if ru < rv then rv else ru
  let rmin := if ru < rv then ru else rv
  have hrmin_lt : rmin < rmax := by
    dsimp [rmin, rmax]; split <;> omega
  have hrmax_n : rmax < n := by
    dsimp [rmax]; split <;> assumption
  have hrmin_n : rmin < n := by omega
  have hrep_rmax : isRep n es rmax = true := by
    dsimp [rmax]; split <;> assumption
  have hreach_max_min : Reach ((u, v) :: es) rmax rmin := by
    have huv' : Reach ((u, v) :: es) u v := Reach.step (Or.inl List.mem_cons_self) (Reach.refl v)
    have hsub : ∀ e ∈ es, e ∈ (u, v) :: es := fun _ h => List.mem_cons_of_mem _ h
    have huru' := reach_mono hsub huru
    have hvrv' := reach_mono hsub hvrv
    dsimp [rmax, rmin]
    split
    · exact reach_trans (reach_symm hvrv') (reach_trans (reach_symm huv') huru')
    · exact reach_trans (reach_symm huru') (reach_trans huv' hvrv')
  have hrep'_rmax : isRep n ((u, v) :: es) rmax = false := by
    cases h : isRep n ((u, v) :: es) rmax
    · rfl
    · exact absurd hreach_max_min ((isRep_iff hv' hrmax_n).mp h rmin hrmin_lt)
  have hagree : ∀ i ∈ List.range n, i ≠ rmax → isRep n es i = isRep n ((u, v) :: es) i := by
    intro i hi hne
    have hin : i < n := List.mem_range.mp hi
    cases hcur : isRep n es i
    · symm
      cases h : isRep n ((u, v) :: es) i
      · rfl
      · exfalso
        have h1 : isRep n es i = true := by
          rw [isRep_iff hv hin]
          intro j hj hreach
          exact absurd (reach_mono (fun _ h => List.mem_cons_of_mem _ h) hreach)
            ((isRep_iff hv' hin).mp h j hj)
        rw [h1] at hcur; cases hcur
    · symm
      rw [isRep_iff hv' hin]
      intro j hj hreach'
      rw [reach_cons_iff] at hreach'
      cases hreach' with
      | inl h1 => exact absurd h1 ((isRep_iff hv hin).mp hcur j hj)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          have hiru : Reach es i ru := reach_trans h3.1 huru
          have hirueq : i = ru := eq_of_isRep_of_reach hv hin hrun hcur hrep_u hiru
          have hrvj : Reach es rv j := reach_trans (reach_symm hvrv) h3.2
          have hrvle : rv ≤ j := le_of_isRep_of_reach hv hrvn hrep_v hrvj
          have hrvlt : rv < ru := by omega
          have : rmax = ru := by dsimp [rmax]; split <;> omega
          exact hne (by omega)
        | inr h4 =>
          have hirv : Reach es i rv := reach_trans h4.1 hvrv
          have hirveq : i = rv := eq_of_isRep_of_reach hv hin hrvn hcur hrep_v hirv
          have hruj : Reach es ru j := reach_trans (reach_symm huru) h4.2
          have hrule : ru ≤ j := le_of_isRep_of_reach hv hrun hrep_u hruj
          have hrult : ru < rv := by omega
          have : rmax = rv := by dsimp [rmax]; split <;> omega
          exact hne (by omega)
  unfold compCount
  have hres := filter_length_cons_drop_one (isRep n es) (isRep n ((u, v) :: es)) rmax (List.range n)
    List.nodup_range (List.mem_range.mpr hrmax_n) hrep_rmax hrep'_rmax hagree
  omega

theorem compCount_cons_bounds {n : Nat} {es : List Edge} {u v : Nat}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hu : u < n) (hvn : v < n) :
    compCount n ((u, v) :: es) ≤ compCount n es ∧
    compCount n es ≤ compCount n ((u, v) :: es) + 1 := by
  by_cases hr : Reach es u v
  · have h := compCount_cons_of_reach hv hu hvn hr
    omega
  · have h := compCount_cons_of_not_reach hv hu hvn hr
    omega

theorem compCount_nu_bounds {n : Nat} : ∀ (es : List Edge),
    (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
    n ≤ compCount n es + es.length ∧ compCount n es ≤ n
  | [], _ => by rw [compCount_nil]; omega
  | (u, v) :: rest, hv => by
    have hv' : ∀ e ∈ rest, e.1 < n ∧ e.2 < n := fun e he => hv e (List.mem_cons_of_mem _ he)
    have huv := hv (u, v) List.mem_cons_self
    dsimp only at huv
    have ih := compCount_nu_bounds rest hv'
    have hb := compCount_cons_bounds hv' huv.1 huv.2
    simp only [List.length_cons]
    omega

def nu (n : Nat) (es : List Edge) : Nat :=
  compCount n es + es.length - n

theorem nu_le_length {n : Nat} {es : List Edge}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : nu n es ≤ es.length := by
  unfold nu
  have h := compCount_nu_bounds es hv
  omega

theorem add_nu_eq {n : Nat} {es : List Edge}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    compCount n es + es.length = n + nu n es := by
  unfold nu
  have h := compCount_nu_bounds es hv
  omega

/-! ### Leaf-Stripping and Simple-Graph Cycle Injection Bound -/

def vertsOf (es : List Edge) : List Nat :=
  es.flatMap (fun e => [e.1, e.2])

theorem vertsOf_length (es : List Edge) : (vertsOf es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [vertsOf, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem mem_vertsOf_iff {x : Nat} {es : List Edge} :
    x ∈ vertsOf es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  unfold vertsOf
  simp only [List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]

private theorem elem_eq_true_iff_mem : ∀ (x : Nat) (L : List Nat), L.elem x = true ↔ x ∈ L
  | _, [] => by simp
  | x, y :: ys => by
    simp only [List.elem_cons, List.mem_cons]
    cases h : (x == y) with
    | true =>
      have hxy : x = y := beq_iff_eq.mp h
      simp [hxy]
    | false =>
      have hne : x ≠ y := fun hxy => by rw [hxy, beq_self_eq_true] at h; cases h
      simp [hne]

def endpointsIn (e : Edge) (es : List Edge) : Bool :=
  (vertsOf es).elem e.1 && (vertsOf es).elem e.2

theorem endpointsIn_iff {e : Edge} {es : List Edge} :
    endpointsIn e es = true ↔ e.1 ∈ vertsOf es ∧ e.2 ∈ vertsOf es := by
  unfold endpointsIn
  rw [Bool.and_eq_true, elem_eq_true_iff_mem, elem_eq_true_iff_mem]

theorem not_reach_of_not_mem_vertsOf : ∀ {es : List Edge} {u v : Nat},
    u ∉ vertsOf es → u ≠ v → ¬ Reach es u v := by
  intro es u v hnot hne hr
  induction hr with
  | refl _ => exact hne rfl
  | @step a b c he _ _ =>
    apply hnot
    rw [mem_vertsOf_iff]
    cases he with
    | inl h1 => exact ⟨(a, b), h1, Or.inl rfl⟩
    | inr h2 => exact ⟨(b, a), h2, Or.inr rfl⟩

theorem reach_iff_cons_erase {es : List Edge} {e : Edge} (he : e ∈ es) :
    ∀ {a b : Nat}, Reach es a b ↔ Reach (e :: es.erase e) a b := by
  have h1 : ∀ x ∈ es, x ∈ e :: es.erase e := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; exact List.mem_cons_self
    · exact List.mem_cons_of_mem e ((List.mem_erase_of_ne hxe).mpr hx)
  have h2 : ∀ x ∈ e :: es.erase e, x ∈ es := by
    intro x hx
    simp only [List.mem_cons] at hx
    exact hx.elim (fun h => h ▸ he) List.mem_of_mem_erase
  intro a b
  exact ⟨reach_mono h1, reach_mono h2⟩

theorem compCount_erase_of_leaf {n : Nat} {es : List Edge} {e : Edge}
    (hv : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 < x.2)
    (he : e ∈ es) (hleaf : endpointsIn e (es.erase e) = false) :
    compCount n es + 1 = compCount n (es.erase e) := by
  have hve : ∀ x ∈ es, x.1 < n ∧ x.2 < n := fun x hx => ⟨(hv x hx).1, (hv x hx).2.1⟩
  have hve' : ∀ x ∈ es.erase e, x.1 < n ∧ x.2 < n :=
    fun x hx => hve x (List.mem_of_mem_erase hx)
  have hve'' : ∀ x ∈ e :: es.erase e, x.1 < n ∧ x.2 < n := by
    intro x hx; simp only [List.mem_cons] at hx
    exact hx.elim (fun h => h ▸ hve e he) (hve' x)
  have hev := hv e he
  have hne : e.1 ≠ e.2 := Nat.ne_of_lt hev.2.2
  have hcongr : compCount n es = compCount n (e :: es.erase e) :=
    compCount_congr hve hve'' (fun a _ b _ => reach_iff_cons_erase he)
  have hnot_reach : ¬ Reach (es.erase e) e.1 e.2 := by
    have hdisj : e.1 ∉ vertsOf (es.erase e) ∨ e.2 ∉ vertsOf (es.erase e) := by
      cases h1 : (vertsOf (es.erase e)).elem e.1 with
      | false =>
        left; intro hm
        have := (elem_eq_true_iff_mem e.1 (vertsOf (es.erase e))).mpr hm
        rw [this] at h1; cases h1
      | true =>
        right; intro hm
        have h1m := (elem_eq_true_iff_mem e.1 (vertsOf (es.erase e))).mp h1
        have := endpointsIn_iff.mpr ⟨h1m, hm⟩
        rw [hleaf] at this; cases this
    cases hdisj with
    | inl h1 => exact not_reach_of_not_mem_vertsOf h1 hne
    | inr h2 =>
      intro hr
      exact not_reach_of_not_mem_vertsOf h2 (Ne.symm hne) (reach_symm hr)
  have hdrop := compCount_cons_of_not_reach hve' hev.1 hev.2.1 hnot_reach
  have he_eq : (e.1, e.2) = e := by cases e; rfl
  rw [he_eq] at hdrop
  omega

theorem exists_redundant_of_nu_pos {n : Nat} : ∀ (m : Nat) (A : List Edge),
    A.length ≤ m →
    (∀ x ∈ A, x.1 < n ∧ x.2 < n ∧ x.1 < x.2) →
    0 < nu n A →
    ∃ e ∈ A, endpointsIn e (A.erase e) = true
  | 0, A, hlen, _, hnu => by
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0
    unfold nu at hnu
    rw [compCount_nil] at hnu
    simp at hnu
  | m + 1, [], _, _, hnu => by
    unfold nu at hnu
    rw [compCount_nil] at hnu
    simp at hnu
  | m + 1, e :: rest, hlen, hv, hnu => by
    by_cases hred : endpointsIn e rest = true
    · refine ⟨e, List.mem_cons_self, ?_⟩
      simpa [List.erase_cons_head] using hred
    · have hfalse : endpointsIn e ((e :: rest).erase e) = false := by
        simp only [List.erase_cons_head]
        cases h : endpointsIn e rest <;> simp_all
      have hdrop := compCount_erase_of_leaf hv List.mem_cons_self hfalse
      simp only [List.erase_cons_head] at hdrop
      have hnu_rest : 0 < nu n rest := by
        unfold nu at hnu ⊢
        simp only [List.length_cons] at hnu
        omega
      have hv_rest : ∀ x ∈ rest, x.1 < n ∧ x.2 < n ∧ x.1 < x.2 :=
        fun x hx => hv x (List.mem_cons_of_mem e hx)
      have ih := exists_redundant_of_nu_pos m rest (by simp at hlen; omega) hv_rest hnu_rest
      rcases ih with ⟨e', he'mem, he'red⟩
      refine ⟨e', List.mem_cons_of_mem e he'mem, ?_⟩
      rw [endpointsIn_iff] at he'red ⊢
      have hsub : ∀ x ∈ rest.erase e', x ∈ (e :: rest).erase e' := by
        intro x hx
        by_cases hxe : e = e'
        · subst hxe; simp only [List.erase_cons_head]; exact List.mem_of_mem_erase hx
        · have hbeq : ¬((e == e') = true) := by simp [hxe]
          rw [List.erase_cons_tail hbeq]
          exact List.mem_cons_of_mem e hx
      have hvsub : ∀ v, v ∈ vertsOf (rest.erase e') → v ∈ vertsOf ((e :: rest).erase e') := by
        intro v hv'
        rw [mem_vertsOf_iff] at hv' ⊢
        rcases hv' with ⟨x, hx, hxv⟩
        exact ⟨x, hsub x hx, hxv⟩
      exact ⟨hvsub _ he'red.1, hvsub _ he'red.2⟩

/-! ### List Injection Bound and Simple-Graph Cycle Injection Theorem -/

theorem list_inj_length_le {α : Type u} {β : Type v} [DecidableEq β]
    (f : α → β) : ∀ (C : List α) (F : List β),
    C.Nodup →
    (∀ x ∈ C, f x ∈ F) →
    (∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y) →
    C.length ≤ F.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, F, hnd, hmem, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    have hfx : f x ∈ F := hmem x List.mem_cons_self
    have hsub : ∀ y ∈ xs, f y ∈ F.erase (f x) := by
      intro y hy
      have hne : f y ≠ f x := by
        intro heq
        have hyx : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
        exact hnd'.1 (hyx ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hmem y (List.mem_cons_of_mem x hy))
    have hinj' : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b :=
      fun a ha b hb heq => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) heq
    have ih := list_inj_length_le f xs (F.erase (f x)) hnd'.2 hsub hinj'
    have herlen : (F.erase (f x)).length + 1 = F.length := by
      rw [List.length_erase_of_mem hfx]
      have hpos : 0 < F.length := List.length_pos_of_mem hfx
      omega
    simp only [List.length_cons]
    omega

theorem nodup_filter {α : Type u} (p : α → Bool) : ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := nodup_filter p hnd'.2
    simp only [List.filter_cons]
    cases p x
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_filter.mp hm).1, ih⟩

theorem filter_split_length {α : Type u} (p : α → Bool) : ∀ (L : List α),
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length
  | [] => rfl
  | x :: xs => by
    have ih := filter_split_length p xs
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem pairs_bound : ∀ (L : List Nat) (P : List Edge),
    P.Nodup →
    (∀ e ∈ P, e.1 < e.2 ∧ e.1 ∈ L ∧ e.2 ∈ L) →
    P.length ≤ choose L.length 2
  | [], P, _, h => by
    cases P with
    | nil => decide
    | cons e _ =>
      have := h e List.mem_cons_self
      simp at this
  | x :: xs, P, hnd, h => by
    let p : Edge → Bool := fun e => (e.1 != x) && (e.2 != x)
    let P1 := P.filter p
    let P2 := P.filter (fun e => !p e)
    have hsplit := filter_split_length p P
    have hP1_nd : P1.Nodup := nodup_filter p hnd
    have hP1_mem : ∀ e ∈ P1, e.1 < e.2 ∧ e.1 ∈ xs ∧ e.2 ∈ xs := by
      intro e he
      have hmem := (List.mem_filter.mp he)
      have hfull := h e hmem.1
      have hp : (e.1 != x) = true ∧ (e.2 != x) = true := by
        simpa [p, Bool.and_eq_true] using hmem.2
      have h1ne : e.1 ≠ x := by simpa [bne_iff_ne] using hp.1
      have h2ne : e.2 ≠ x := by simpa [bne_iff_ne] using hp.2
      refine ⟨hfull.1, ?_, ?_⟩
      · cases hfull.2.1 with
        | head => exact absurd rfl h1ne
        | tail _ hm => exact hm
      · cases hfull.2.2 with
        | head => exact absurd rfl h2ne
        | tail _ hm => exact hm
    have h1 := pairs_bound xs P1 hP1_nd hP1_mem
    let other : Edge → Nat := fun e => if e.1 = x then e.2 else e.1
    have hP2_nd : P2.Nodup := nodup_filter _ hnd
    have hP2_mem : ∀ e ∈ P2, other e ∈ xs := by
      intro e he
      have hmem := List.mem_filter.mp he
      have hfull := h e hmem.1
      have hnp : p e = false := by
        cases hpe : p e <;> simp_all
      have hor : e.1 = x ∨ e.2 = x := by
        dsimp [p] at hnp
        cases h1b : (e.1 != x) <;> cases h2b : (e.2 != x) <;> simp_all [bne_iff_ne]
      dsimp [other]
      by_cases h1x : e.1 = x
      · simp only [h1x, ↓reduceIte]
        have h2ne : e.2 ≠ x := by have := hfull.1; omega
        cases hfull.2.2 with
        | head => exact absurd rfl h2ne
        | tail _ hm => exact hm
      · simp only [h1x, ↓reduceIte]
        cases hfull.2.1 with
        | head => exact absurd rfl h1x
        | tail _ hm => exact hm
    have hP2_inj : ∀ e₁ ∈ P2, ∀ e₂ ∈ P2, other e₁ = other e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      have hf1 := h e₁ (List.mem_filter.mp he₁).1
      have hf2 := h e₂ (List.mem_filter.mp he₂).1
      have hor1 : e₁.1 = x ∨ e₁.2 = x := by
        have hnp := (List.mem_filter.mp he₁).2
        dsimp [p] at hnp
        cases h1b : (e₁.1 != x) <;> cases h2b : (e₁.2 != x) <;> simp_all [bne_iff_ne]
      have hor2 : e₂.1 = x ∨ e₂.2 = x := by
        have hnp := (List.mem_filter.mp he₂).2
        dsimp [p] at hnp
        cases h1b : (e₂.1 != x) <;> cases h2b : (e₂.2 != x) <;> simp_all [bne_iff_ne]
      cases hor1 with
      | inl h11 =>
        have ho1 : other e₁ = e₁.2 := by simp [other, h11]
        cases hor2 with
        | inl h21 =>
          have ho2 : other e₂ = e₂.2 := by simp [other, h21]
          have : e₁.2 = e₂.2 := by rw [← ho1, ← ho2, heq]
          cases e₁; cases e₂; simp_all
        | inr h22 =>
          have h21ne : e₂.1 ≠ x := by have := hf2.1; omega
          have ho2 : other e₂ = e₂.1 := by simp [other, h21ne]
          have : e₁.2 = e₂.1 := by rw [← ho1, ← ho2, heq]
          have := hf1.1; have := hf2.1; omega
      | inr h12 =>
        have h11ne : e₁.1 ≠ x := by have := hf1.1; omega
        have ho1 : other e₁ = e₁.1 := by simp [other, h11ne]
        cases hor2 with
        | inl h21 =>
          have ho2 : other e₂ = e₂.2 := by simp [other, h21]
          have : e₁.1 = e₂.2 := by rw [← ho1, ← ho2, heq]
          have := hf1.1; have := hf2.1; omega
        | inr h22 =>
          have h21ne : e₂.1 ≠ x := by have := hf2.1; omega
          have ho2 : other e₂ = e₂.1 := by simp [other, h21ne]
          have : e₁.1 = e₂.1 := by rw [← ho1, ← ho2, heq]
          cases e₁; cases e₂; simp_all
    have h2 := list_inj_length_le other P2 xs hP2_nd hP2_mem hP2_inj
    have hch : choose (x :: xs).length 2 = choose xs.length 2 + xs.length := by
      simp only [List.length_cons, choose_succ_succ, choose_one_right]
    rw [hch]
    dsimp only [P1, P2] at h1 h2
    omega

theorem flatMap_length_le_mul {α : Type u} {β : Type v} (g : α → List β) (M : Nat) :
    ∀ (L : List α), (∀ x ∈ L, (g x).length ≤ M) →
    (L.flatMap g).length ≤ L.length * M
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x List.mem_cons_self
    have ih := flatMap_length_le_mul g M xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem nodup_sublistsLen {α : Type u} : ∀ (k : Nat) (L : List α),
    L.Nodup → (sublistsLen k L).Nodup
  | 0, L, _ => by cases L <;> exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | _ + 1, [], _ => List.nodup_nil
  | k + 1, x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ih1 := nodup_sublistsLen k xs hnd'.2
    have ih2 := nodup_sublistsLen (k + 1) xs hnd'.2
    simp only [sublistsLen]
    apply List.nodup_append.mpr
    refine ⟨?_, ih2, ?_⟩
    · have hmap : ∀ (M : List (List α)), M.Nodup → (M.map (x :: ·)).Nodup := by
        intro M hM
        induction M with
        | nil => exact List.nodup_nil
        | cons b bs ihb =>
          have hbnd := List.nodup_cons.mp hM
          simp only [List.map_cons]
          apply List.nodup_cons.mpr
          refine ⟨?_, ihb hbnd.2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b', hb', heq⟩
          injection heq with _ hbb'
          exact hbnd.1 (hbb' ▸ hb')
      exact hmap (sublistsLen k xs) ih1
    · intro A hA1 B hB2 heq
      subst heq
      rcases List.mem_map.mp hA1 with ⟨B', _, rfl⟩
      exact hnd'.1 (mem_sublistsLen_subset hB2 List.mem_cons_self)

def findRedundantEdge (A : List Edge) : Edge :=
  match A.find? (fun e => endpointsIn e (A.erase e)) with
  | some e => e
  | none => (0, 0)

theorem findRedundantEdge_spec {n : Nat} {A : List Edge}
    (hv : ∀ x ∈ A, x.1 < n ∧ x.2 < n ∧ x.1 < x.2) (hnu : 0 < nu n A) :
    findRedundantEdge A ∈ A ∧ endpointsIn (findRedundantEdge A) (A.erase (findRedundantEdge A)) = true := by
  have hex := exists_redundant_of_nu_pos A.length A (Nat.le_refl _) hv hnu
  rcases hex with ⟨e₀, he₀mem, he₀red⟩
  unfold findRedundantEdge
  cases hfind : A.find? (fun e => endpointsIn e (A.erase e)) with
  | some e =>
    have h1 := List.mem_of_find?_eq_some hfind
    have h2 := List.find?_some hfind
    exact ⟨h1, h2⟩
  | none =>
    have hnone := List.find?_eq_none.mp hfind e₀ he₀mem
    exact absurd he₀red hnone

theorem simple_graph_cycle_injection_bound (G : SimpleGraph) (k : Nat) (hk : 1 ≤ k) :
    ((sublistsLen k G.edges).filter (fun A => 0 < nu G.n A)).length ≤
      choose G.edges.length (k - 1) * choose (2 * k - 2) 2 := by
  let C := (sublistsLen k G.edges).filter (fun A => 0 < nu G.n A)
  let F := (sublistsLen (k - 1) G.edges).flatMap (fun B =>
    (G.edges.filter (fun e => endpointsIn e B)).map (fun e => (B, e)))
  let wit : List Edge → List Edge × Edge := fun A => (A.erase (findRedundantEdge A), findRedundantEdge A)
  have hC_nd : C.Nodup := nodup_filter _ (nodup_sublistsLen k G.edges G.edges_nodup)
  have hC_mem : ∀ A ∈ C, wit A ∈ F := by
    intro A hA
    have hA' := List.mem_filter.mp hA
    have hAsub := hA'.1
    have hAnu : 0 < nu G.n A := by simpa using hA'.2
    have hAv : ∀ x ∈ A, x.1 < G.n ∧ x.2 < G.n ∧ x.1 < x.2 :=
      fun x hx => G.edges_valid x (mem_sublistsLen_subset hAsub hx)
    have hspec := findRedundantEdge_spec hAv hAnu
    have hk1 : k = (k - 1) + 1 := by omega
    have hAsub' : A ∈ sublistsLen ((k - 1) + 1) G.edges := hk1 ▸ hAsub
    have hBmem : A.erase (findRedundantEdge A) ∈ sublistsLen (k - 1) G.edges :=
      erase_mem_sublistsLen G.edges_nodup hAsub' hspec.1
    have hemem : findRedundantEdge A ∈ G.edges := mem_sublistsLen_subset hAsub hspec.1
    dsimp [F, wit]
    rw [List.mem_flatMap]
    refine ⟨A.erase (findRedundantEdge A), hBmem, ?_⟩
    rw [List.mem_map]
    refine ⟨findRedundantEdge A, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨hemem, hspec.2⟩
  have hC_inj : ∀ A₁ ∈ C, ∀ A₂ ∈ C, wit A₁ = wit A₂ → A₁ = A₂ := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h1' := List.mem_filter.mp hA₁
    have h2' := List.mem_filter.mp hA₂
    have hAv1 : ∀ x ∈ A₁, x.1 < G.n ∧ x.2 < G.n ∧ x.1 < x.2 :=
      fun x hx => G.edges_valid x (mem_sublistsLen_subset h1'.1 hx)
    have hAv2 : ∀ x ∈ A₂, x.1 < G.n ∧ x.2 < G.n ∧ x.1 < x.2 :=
      fun x hx => G.edges_valid x (mem_sublistsLen_subset h2'.1 hx)
    have hs1 := findRedundantEdge_spec hAv1 (by simpa using h1'.2)
    have hs2 := findRedundantEdge_spec hAv2 (by simpa using h2'.2)
    dsimp [wit] at heq
    injection heq with herase he_eq
    have he2 : findRedundantEdge A₁ ∈ A₂ := he_eq ▸ hs2.1
    have her2 : A₁.erase (findRedundantEdge A₁) = A₂.erase (findRedundantEdge A₁) := by
      rw [← he_eq] at herase; exact herase
    exact mem_sublistsLen_erase_uniq G.edges_nodup h1'.1 h2'.1 hs1.1 he2 her2
  have hlen1 := list_inj_length_le wit C F hC_nd hC_mem hC_inj
  have hF_bound : F.length ≤ (sublistsLen (k - 1) G.edges).length * choose (2 * k - 2) 2 := by
    apply flatMap_length_le_mul
    intro B hB
    rw [List.length_map]
    let EB := G.edges.filter (fun e => endpointsIn e B)
    have hEB_nd : EB.Nodup := nodup_filter _ G.edges_nodup
    have hEB_mem : ∀ e ∈ EB, e.1 < e.2 ∧ e.1 ∈ vertsOf B ∧ e.2 ∈ vertsOf B := by
      intro e he
      have he' := List.mem_filter.mp he
      have hv := G.edges_valid e he'.1
      have hep := endpointsIn_iff.mp he'.2
      exact ⟨hv.2.2, hep.1, hep.2⟩
    have hpb := pairs_bound (vertsOf B) EB hEB_nd hEB_mem
    have hBlen : (vertsOf B).length = 2 * k - 2 := by
      rw [vertsOf_length, mem_sublistsLen_length hB]
      omega
    rw [hBlen] at hpb
    exact hpb
  rw [sublistsLen_length] at hF_bound
  exact Nat.le_trans hlen1 hF_bound

/-! ## 4. Parameterized Tutte Polynomial, Hyperbola Factorization & FPTRAS/FPRAS Theorems -/

def tuttek (G : SimpleGraph) (k : Nat) (x y : RatQ) : RatQ :=
  let cE := compCount G.n G.edges
  let u := RatQ.sub x RatQ.one
  let v := RatQ.sub y RatQ.one
  RatQ.qSum ((sublistsLen k G.edges).map (fun A =>
    RatQ.mul (RatQ.pow u (compCount G.n A - cE)) (RatQ.pow v (nu G.n A))))

def polyPk (G : SimpleGraph) (k : Nat) (q : RatQ) : RatQ :=
  RatQ.qSum ((sublistsLen k G.edges).map (fun A => RatQ.pow q (nu G.n A)))

theorem tuttek_congr {G : SimpleGraph} {k : Nat} {x₁ x₂ y₁ y₂ : RatQ}
    (hx : x₁ ≈ x₂) (hy : y₁ ≈ y₂) : tuttek G k x₁ y₁ ≈ tuttek G k x₂ y₂ := by
  unfold tuttek
  apply RatQ.qSum_map_congr
  intro A _
  have hu : RatQ.sub x₁ RatQ.one ≈ RatQ.sub x₂ RatQ.one :=
    RatQ.add_congr hx (RatQ.qEq_refl _)
  have hv : RatQ.sub y₁ RatQ.one ≈ RatQ.sub y₂ RatQ.one :=
    RatQ.add_congr hy (RatQ.qEq_refl _)
  exact RatQ.mul_congr (RatQ.pow_congr hu _) (RatQ.pow_congr hv _)

theorem polyPk_congr {G : SimpleGraph} {k : Nat} {q₁ q₂ : RatQ}
    (hq : q₁ ≈ q₂) : polyPk G k q₁ ≈ polyPk G k q₂ := by
  unfold polyPk
  apply RatQ.qSum_map_congr
  intro A _
  exact RatQ.pow_congr hq _

private theorem graph_valid_sublist {G : SimpleGraph} {k : Nat} {A : List Edge}
    (hA : A ∈ sublistsLen k G.edges) : ∀ e ∈ A, e.1 < G.n ∧ e.2 < G.n := by
  intro e he
  have h := G.edges_valid e (mem_sublistsLen_subset hA he)
  exact ⟨h.1, h.2.1⟩

private theorem graph_edges_valid_pairs (G : SimpleGraph) :
    ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n :=
  fun e he => ⟨(G.edges_valid e he).1, (G.edges_valid e he).2.1⟩

/-- Exact Hyperbola Factorization Identity:
    For `u = x - 1 ≠ 0`, `v = y - 1`, `q = u * v`,
    `T^k_G(x, y) = (x - 1)^{|V| - k(E) - k} * P_{G, k}(q)`. -/
theorem tutte_hyperbola_factorization (G : SimpleGraph) (k : Nat) (x y : RatQ)
    (hu : (RatQ.sub x RatQ.one).num ≠ 0) :
    let u := RatQ.sub x RatQ.one
    let v := RatQ.sub y RatQ.one
    let q := RatQ.mul u v
    let cE := compCount G.n G.edges
    tuttek G k x y ≈
      RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) (polyPk G k q) := by
  intro u v q cE
  unfold tuttek polyPk
  have hfact := RatQ.qSum_mul_left
    (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int)))
    (fun A => RatQ.pow q (nu G.n A))
    (sublistsLen k G.edges)
  refine RatQ.qEq_trans ?_ hfact
  apply RatQ.qSum_map_congr
  intro A hA
  have hAv := graph_valid_sublist hA
  have hAlen : A.length = k := mem_sublistsLen_length hA
  have hsub : ∀ e ∈ A, e ∈ G.edges := fun e he => mem_sublistsLen_subset hA he
  have hcE_le : cE ≤ compCount G.n A :=
    compCount_le_of_subset hAv (graph_edges_valid_pairs G) hsub
  have hadd := add_nu_eq hAv
  rw [hAlen] at hadd
  have hexp : ((G.n : Int) - (cE : Int) - (k : Int)) + Int.ofNat (nu G.n A)
            = Int.ofNat (compCount G.n A - cE) := by
    rw [RatQ.ofNat_eq, RatQ.ofNat_eq]
    omega
  have hz := RatQ.zpow_add_nat u hu ((G.n : Int) - (cE : Int) - (k : Int)) (nu G.n A)
  rw [hexp] at hz
  have hz' : RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) (RatQ.pow u (nu G.n A))
           ≈ RatQ.pow u (compCount G.n A - cE) := RatQ.qEq_symm hz
  have hpow : RatQ.pow q (nu G.n A) ≈ RatQ.mul (RatQ.pow u (nu G.n A)) (RatQ.pow v (nu G.n A)) :=
    RatQ.mul_pow u v (nu G.n A)
  have h1 : RatQ.mul (RatQ.pow u (compCount G.n A - cE)) (RatQ.pow v (nu G.n A))
          ≈ RatQ.mul (RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) (RatQ.pow u (nu G.n A)))
              (RatQ.pow v (nu G.n A)) :=
    RatQ.mul_congr (RatQ.qEq_symm hz') (RatQ.qEq_refl _)
  have h2 : RatQ.mul (RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) (RatQ.pow u (nu G.n A)))
              (RatQ.pow v (nu G.n A))
          ≈ RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int)))
              (RatQ.mul (RatQ.pow u (nu G.n A)) (RatQ.pow v (nu G.n A))) :=
    RatQ.mul_assoc _ _ _
  have h3 : RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int)))
              (RatQ.mul (RatQ.pow u (nu G.n A)) (RatQ.pow v (nu G.n A)))
          ≈ RatQ.mul (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) (RatQ.pow q (nu G.n A)) :=
    RatQ.mul_congr (RatQ.qEq_refl _) (RatQ.qEq_symm hpow)
  exact RatQ.qEq_trans h1 (RatQ.qEq_trans h2 h3)

private theorem inv_num_ne_zero (a : RatQ) (ha : a.num ≠ 0) : (RatQ.inv a ha).num ≠ 0 := by
  unfold RatQ.inv
  split <;> dsimp only <;> rw [RatQ.ofNat_eq] <;> have := a.den_pos <;> omega

private theorem zpow_num_ne_zero (a : RatQ) (ha : a.num ≠ 0) :
    ∀ z : Int, (RatQ.zpow a ha z).num ≠ 0
  | Int.ofNat n => RatQ.pow_num_ne_zero a ha n
  | Int.negSucc n => RatQ.pow_num_ne_zero (RatQ.inv a ha) (inv_num_ne_zero a ha) (n + 1)

theorem zpow_mul_zpow_inv (u₁ u₂ : RatQ) (hu1 : u₁.num ≠ 0) (hu2 : u₂.num ≠ 0) :
    ∀ z : Int,
      RatQ.mul (RatQ.zpow (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 (inv_num_ne_zero u₁ hu1)) z)
               (RatQ.zpow u₁ hu1 z)
      ≈ RatQ.zpow u₂ hu2 z := by
  intro z
  have hinv1 : (RatQ.inv u₁ hu1).num ≠ 0 := inv_num_ne_zero u₁ hu1
  have hratio : RatQ.mul (RatQ.mul u₂ (RatQ.inv u₁ hu1)) u₁ ≈ u₂ := by
    calc
      RatQ.mul (RatQ.mul u₂ (RatQ.inv u₁ hu1)) u₁
          ≈ RatQ.mul u₂ (RatQ.mul (RatQ.inv u₁ hu1) u₁) := RatQ.mul_assoc _ _ _
      _   ≈ RatQ.mul u₂ (RatQ.mul u₁ (RatQ.inv u₁ hu1)) := RatQ.mul_congr (RatQ.qEq_refl _) (RatQ.mul_comm _ _)
      _   ≈ RatQ.mul u₂ RatQ.one := RatQ.mul_congr (RatQ.qEq_refl _) (RatQ.mul_inv_cancel u₁ hu1)
      _   ≈ u₂ := RatQ.mul_one u₂
  cases z with
  | ofNat n =>
    simp only [RatQ.zpow]
    calc
      RatQ.mul (RatQ.pow (RatQ.mul u₂ (RatQ.inv u₁ hu1)) n) (RatQ.pow u₁ n)
          ≈ RatQ.pow (RatQ.mul (RatQ.mul u₂ (RatQ.inv u₁ hu1)) u₁) n := RatQ.qEq_symm (RatQ.mul_pow _ _ n)
      _   ≈ RatQ.pow u₂ n := RatQ.pow_congr hratio n
  | negSucc n =>
    simp only [RatQ.zpow]
    have hinv_ratio : RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1)
                    ≈ RatQ.inv u₂ hu2 := by
      have hmul_c : RatQ.mul u₂ (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1))
                  ≈ RatQ.one := by
        calc
          RatQ.mul u₂ (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1))
              ≈ RatQ.mul (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) := by
                unfold RatQ.qEq RatQ.mul; dsimp only; simp only [RatQ.ofNat_mul_eq]; ac_rfl
          _   ≈ RatQ.one := RatQ.mul_inv_cancel _ _
      calc
        RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1)
            ≈ RatQ.mul RatQ.one (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1)) :=
              RatQ.qEq_symm (RatQ.one_mul _)
        _   ≈ RatQ.mul (RatQ.mul (RatQ.inv u₂ hu2) u₂) (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1)) :=
              RatQ.mul_congr (RatQ.qEq_symm (RatQ.qEq_trans (RatQ.mul_comm _ _) (RatQ.mul_inv_cancel u₂ hu2))) (RatQ.qEq_refl _)
        _   ≈ RatQ.mul (RatQ.inv u₂ hu2) (RatQ.mul u₂ (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1))) :=
              RatQ.mul_assoc _ _ _
        _   ≈ RatQ.mul (RatQ.inv u₂ hu2) RatQ.one := RatQ.mul_congr (RatQ.qEq_refl _) hmul_c
        _   ≈ RatQ.inv u₂ hu2 := RatQ.mul_one _
    calc
      RatQ.mul (RatQ.pow (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (n + 1)) (RatQ.pow (RatQ.inv u₁ hu1) (n + 1))
          ≈ RatQ.pow (RatQ.mul (RatQ.inv (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)) (RatQ.inv u₁ hu1)) (n + 1) :=
            RatQ.qEq_symm (RatQ.mul_pow _ _ (n + 1))
      _   ≈ RatQ.pow (RatQ.inv u₂ hu2) (n + 1) := RatQ.pow_congr hinv_ratio (n + 1)

/-- Exact Hyperbola Scaling Invariance:
    All points on the same hyperbola `(x - 1)(y - 1) = q ≠ 0` have the exact
    same FPTRAS and FPRAS complexity (up to a poly-time computable nonzero scaling factor). -/
theorem tutte_same_hyperbola_scaling (G : SimpleGraph) (k : Nat) (x₁ y₁ x₂ y₂ : RatQ)
    (hu1 : (RatQ.sub x₁ RatQ.one).num ≠ 0) (hu2 : (RatQ.sub x₂ RatQ.one).num ≠ 0)
    (hq : RatQ.mul (RatQ.sub x₁ RatQ.one) (RatQ.sub y₁ RatQ.one)
        ≈ RatQ.mul (RatQ.sub x₂ RatQ.one) (RatQ.sub y₂ RatQ.one)) :
    let u₁ := RatQ.sub x₁ RatQ.one
    let u₂ := RatQ.sub x₂ RatQ.one
    let cE := compCount G.n G.edges
    let hinv1 : (RatQ.inv u₁ hu1).num ≠ 0 := inv_num_ne_zero u₁ hu1
    let scale := RatQ.zpow (RatQ.mul u₂ (RatQ.inv u₁ hu1)) (Int.mul_ne_zero hu2 hinv1)
                   ((G.n : Int) - (cE : Int) - (k : Int))
    tuttek G k x₂ y₂ ≈ RatQ.mul scale (tuttek G k x₁ y₁) := by
  intro u₁ u₂ cE hinv1 scale
  have hf1 := tutte_hyperbola_factorization G k x₁ y₁ hu1
  have hf2 := tutte_hyperbola_factorization G k x₂ y₂ hu2
  have hpk : polyPk G k (RatQ.mul u₂ (RatQ.sub y₂ RatQ.one))
           ≈ polyPk G k (RatQ.mul u₁ (RatQ.sub y₁ RatQ.one)) :=
    polyPk_congr (RatQ.qEq_symm hq)
  have hz := zpow_mul_zpow_inv u₁ u₂ hu1 hu2 ((G.n : Int) - (cE : Int) - (k : Int))
  calc
    tuttek G k x₂ y₂
        ≈ RatQ.mul (RatQ.zpow u₂ hu2 ((G.n : Int) - (cE : Int) - (k : Int)))
            (polyPk G k (RatQ.mul u₂ (RatQ.sub y₂ RatQ.one))) := hf2
    _   ≈ RatQ.mul (RatQ.mul scale (RatQ.zpow u₁ hu1 ((G.n : Int) - (cE : Int) - (k : Int))))
            (polyPk G k (RatQ.mul u₁ (RatQ.sub y₁ RatQ.one))) :=
          RatQ.mul_congr (RatQ.qEq_symm hz) hpk
    _   ≈ RatQ.mul scale (RatQ.mul (RatQ.zpow u₁ hu1 ((G.n : Int) - (cE : Int) - (k : Int)))
            (polyPk G k (RatQ.mul u₁ (RatQ.sub y₁ RatQ.one)))) :=
          RatQ.mul_assoc _ _ _
    _   ≈ RatQ.mul scale (tuttek G k x₁ y₁) :=
          RatQ.mul_congr (RatQ.qEq_refl _) (RatQ.qEq_symm hf1)

/-! ### Part 4A: Positive-Weight Region `(x - 1)(y - 1) > 1` (Sign + Moment Ratio ≤ q^k) -/

theorem pos_region_polyPk_lower (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hq : RatQ.one ≤q q) :
    RatQ.ofNat (choose G.edges.length k) ≤q polyPk G k q := by
  unfold polyPk
  have hterm : ∀ A ∈ sublistsLen k G.edges, RatQ.one ≤q RatQ.pow q (nu G.n A) :=
    fun A _ => RatQ.one_le_pow hq (nu G.n A)
  have hsum := RatQ.qSum_le_qSum (fun _ => RatQ.one) (fun A => RatQ.pow q (nu G.n A))
    (sublistsLen k G.edges) hterm
  have hconst := RatQ.qSum_const RatQ.one (sublistsLen k G.edges)
  have hlen : (sublistsLen k G.edges).length = choose G.edges.length k :=
    sublistsLen_length k G.edges
  have h1 : RatQ.ofNat (choose G.edges.length k) ≈ RatQ.mul (RatQ.ofNat (sublistsLen k G.edges).length) RatQ.one := by
    rw [hlen]; exact RatQ.qEq_symm (RatQ.mul_one _)
  exact RatQ.le_congr (RatQ.qEq_symm h1) (RatQ.qEq_refl _)
    (RatQ.le_congr hconst (RatQ.qEq_refl _) hsum)

theorem pos_region_polyPk_pos (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hq : RatQ.one ≤q q) (hk : k ≤ G.edges.length) :
    RatQ.zero <q polyPk G k q := by
  have hc : 0 < choose G.edges.length k := choose_pos hk
  have h0c : RatQ.zero <q RatQ.ofNat (choose G.edges.length k) := by
    unfold RatQ.lt RatQ.zero RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_one_eq, RatQ.ofNat_zero_eq, Int.zero_mul, Int.mul_one, RatQ.ofNat_eq]
    omega
  exact RatQ.lt_of_lt_of_le h0c (pos_region_polyPk_lower G k q hq)

private theorem int_pos_of_mul_pos_right {a b : Int} (hab : 0 < a * b) (hb : 0 < b) : 0 < a := by
  by_cases ha : 0 < a
  · exact ha
  · exfalso
    have ha0 : 0 ≤ -a := by omega
    have hnonneg : 0 ≤ (-a) * b := Int.mul_nonneg ha0 (Int.le_of_lt hb)
    rw [Int.neg_mul] at hnonneg
    omega

theorem sgn_congr_of_qEq {a b : RatQ} (h : a ≈ b) : RatQ.sgn a = RatQ.sgn b := by
  unfold RatQ.qEq at h
  unfold RatQ.sgn
  have hda : (0 : Int) < Int.ofNat a.den := by rw [RatQ.ofNat_eq]; have := a.den_pos; omega
  have hdb : (0 : Int) < Int.ofNat b.den := by rw [RatQ.ofNat_eq]; have := b.den_pos; omega
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hpos : 0 < a.num * Int.ofNat b.den := Int.mul_pos ha1 hdb
      rw [h] at hpos
      exact int_pos_of_mul_pos_right hpos hda
    simp [ha1, hb1]
  · by_cases ha2 : a.num < 0
    · have hb2 : b.num < 0 := by
        have hneg : 0 < (-a.num) * Int.ofNat b.den := Int.mul_pos (by omega) hdb
        rw [Int.neg_mul, h, ← Int.neg_mul] at hneg
        have : 0 < -b.num := int_pos_of_mul_pos_right hneg hda
        omega
      have hb1 : ¬ (0 < b.num) := by omega
      simp [ha1, ha2, hb1, hb2]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        have hda_ne : Int.ofNat a.den ≠ 0 := RatQ.int_den_ne_zero a.den a.den_pos
        by_cases hbn : b.num = 0
        · exact hbn
        · exfalso
          have hmul_ne : b.num * Int.ofNat a.den ≠ 0 := Int.mul_ne_zero hbn hda_ne
          exact hmul_ne h.symm
      have h1 : ¬ (0 < b.num) := by omega
      have h2 : ¬ (b.num < 0) := by omega
      simp [ha1, ha2, h1, h2]

theorem pos_region_exact_sign (G : SimpleGraph) (k : Nat) (x y : RatQ)
    (hu : (RatQ.sub x RatQ.one).num ≠ 0) (hk : k ≤ G.edges.length)
    (hq : RatQ.one ≤q RatQ.mul (RatQ.sub x RatQ.one) (RatQ.sub y RatQ.one)) :
    let u := RatQ.sub x RatQ.one
    let cE := compCount G.n G.edges
    RatQ.sgn (tuttek G k x y) = RatQ.sgn (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) := by
  intro u cE
  have hfact := tutte_hyperbola_factorization G k x y hu
  have hpos := pos_region_polyPk_pos G k (RatQ.mul u (RatQ.sub y RatQ.one)) hq hk
  have hsgn_pos : RatQ.sgn (polyPk G k (RatQ.mul u (RatQ.sub y RatQ.one))) = 1 := by
    have hnum : 0 < (polyPk G k (RatQ.mul u (RatQ.sub y RatQ.one))).num := RatQ.pos_iff.mp hpos
    unfold RatQ.sgn; simp [hnum]
  rw [sgn_congr_of_qEq hfact, RatQ.sgn_mul, hsgn_pos, Int.mul_one]

/-- Positive-weight second-moment bound (denominator-free):
    `choose m k * ∑ q^{2 ν(A)} ≤ q^k * (P_{G, k}(q))^2`.
    Equivalently, `E[X^2] ≤ q^k * E[X]^2` for uniform `A ∈ choose E k`. -/
theorem pos_region_second_moment_bound (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hq : RatQ.one ≤q q) (hk : k ≤ G.edges.length) :
    let sqSum := RatQ.qSum ((sublistsLen k G.edges).map (fun A => RatQ.pow q (2 * nu G.n A)))
    sqSum ≤q RatQ.mul (RatQ.pow q k) (polyPk G k q) ∧
    RatQ.mul (RatQ.ofNat (choose G.edges.length k)) sqSum ≤q
      RatQ.mul (RatQ.pow q k) (RatQ.mul (polyPk G k q) (polyPk G k q)) := by
  intro sqSum
  have h0 : RatQ.zero ≤q RatQ.one := by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide
  have hpowk0 : RatQ.zero ≤q RatQ.pow q k := RatQ.le_trans h0 (RatQ.one_le_pow hq k)
  have h1 : sqSum ≤q RatQ.mul (RatQ.pow q k) (polyPk G k q) := by
    unfold sqSum polyPk
    have hterm : ∀ A ∈ sublistsLen k G.edges,
        RatQ.pow q (2 * nu G.n A) ≤q RatQ.mul (RatQ.pow q k) (RatQ.pow q (nu G.n A)) := by
      intro A hA
      have hAv := graph_valid_sublist hA
      have hnu_le : nu G.n A ≤ k := by
        rw [← mem_sublistsLen_length hA]
        exact nu_le_length hAv
      have hsplit : 2 * nu G.n A = nu G.n A + nu G.n A := by omega
      have hadd := RatQ.pow_add q (nu G.n A) (nu G.n A)
      rw [← hsplit] at hadd
      have hqnu0 : RatQ.zero ≤q RatQ.pow q (nu G.n A) :=
        RatQ.le_trans h0 (RatQ.one_le_pow hq (nu G.n A))
      have hle_k := RatQ.pow_le_pow_of_one_le hq hnu_le
      have hmul := RatQ.mul_le_mul_of_nonneg_right hqnu0 hle_k
      exact RatQ.le_congr (RatQ.qEq_symm hadd) (RatQ.qEq_refl _) hmul
    have hsum := RatQ.qSum_le_qSum (fun A => RatQ.pow q (2 * nu G.n A))
      (fun A => RatQ.mul (RatQ.pow q k) (RatQ.pow q (nu G.n A)))
      (sublistsLen k G.edges) hterm
    have hfac := RatQ.qSum_mul_left (RatQ.pow q k) (fun A => RatQ.pow q (nu G.n A))
      (sublistsLen k G.edges)
    exact RatQ.le_congr (RatQ.qEq_refl _) hfac hsum
  refine ⟨h1, ?_⟩
  have hP_pos := pos_region_polyPk_lower G k q hq
  have hP0 : RatQ.zero ≤q polyPk G k q := RatQ.lt_le (pos_region_polyPk_pos G k q hq hk)
  have hch0 : RatQ.zero ≤q RatQ.ofNat (choose G.edges.length k) := by
    unfold RatQ.le RatQ.zero RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_one_eq, RatQ.ofNat_zero_eq, Int.zero_mul, Int.mul_one, RatQ.ofNat_eq]
    omega
  have step1 := RatQ.mul_le_mul_of_nonneg_left hch0 h1
  have step2' : RatQ.mul (RatQ.ofNat (choose G.edges.length k)) (RatQ.mul (RatQ.pow q k) (polyPk G k q))
              ≤q RatQ.mul (RatQ.pow q k) (RatQ.mul (polyPk G k q) (polyPk G k q)) := by
    have hcomm1 : RatQ.mul (RatQ.ofNat (choose G.edges.length k)) (RatQ.mul (RatQ.pow q k) (polyPk G k q))
                ≈ RatQ.mul (RatQ.pow q k) (RatQ.mul (RatQ.ofNat (choose G.edges.length k)) (polyPk G k q)) := by
      unfold RatQ.qEq RatQ.mul; dsimp only; simp only [RatQ.ofNat_mul_eq]; ac_rfl
    have hmul := RatQ.mul_le_mul_of_nonneg_left hpowk0 (RatQ.mul_le_mul_of_nonneg_right hP0 hP_pos)
    exact RatQ.le_congr (RatQ.qEq_symm hcomm1) (RatQ.qEq_refl _) hmul
  exact RatQ.le_trans step1 step2'

/-! ### Part 4B: Mixed-Sign Region `(x - 1)(y - 1) < 0` (Domination Threshold & Moment Bound) -/

theorem pow_nonneg_of_nonneg {a : RatQ} (ha : RatQ.zero ≤q a) : ∀ k : Nat, RatQ.zero ≤q RatQ.pow a k
  | 0 => by unfold RatQ.le RatQ.zero RatQ.pow RatQ.one RatQ.ofNat; decide
  | k + 1 => by
    simp only [RatQ.pow]
    have h0 : RatQ.zero ≤q RatQ.mul a RatQ.zero := by
      unfold RatQ.le RatQ.mul RatQ.zero RatQ.ofNat; dsimp only
      rw [RatQ.ofNat_zero_eq, Int.mul_zero, Int.zero_mul, Int.zero_mul]
      exact Int.le_refl 0
    exact RatQ.le_trans h0 (RatQ.mul_le_mul_of_nonneg_left ha (pow_nonneg_of_nonneg ha k))

theorem pow_le_one_of_le_one {a : RatQ} (ha0 : RatQ.zero ≤q a) (ha1 : a ≤q RatQ.one) :
    ∀ k : Nat, RatQ.pow a k ≤q RatQ.one
  | 0 => RatQ.le_refl _
  | k + 1 => by
    simp only [RatQ.pow]
    have h1 := RatQ.mul_le_mul_of_nonneg_left ha0 (pow_le_one_of_le_one ha0 ha1 k)
    exact RatQ.le_trans (RatQ.le_congr (RatQ.qEq_refl _) (RatQ.mul_one a) h1) ha1

def boundU (q : RatQ) (k : Nat) : RatQ :=
  RatQ.add RatQ.one (RatQ.pow (RatQ.abs q) k)

theorem pow_abs_le_boundU (q : RatQ) : ∀ {j k : Nat}, j ≤ k →
    RatQ.pow (RatQ.abs q) j ≤q boundU q k := by
  intro j k hjk
  have h0 : RatQ.zero ≤q RatQ.one := by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide
  have habs0 : RatQ.zero ≤q RatQ.abs q := RatQ.abs_nonneg q
  have hpowk0 : RatQ.zero ≤q RatQ.pow (RatQ.abs q) k := pow_nonneg_of_nonneg habs0 k
  unfold boundU
  by_cases h1 : RatQ.one ≤q RatQ.abs q
  · have hjk' := RatQ.pow_le_pow_of_one_le h1 hjk
    have hadd := RatQ.add_le_add h0 (RatQ.le_refl (RatQ.pow (RatQ.abs q) k))
    exact RatQ.le_trans hjk' (RatQ.le_congr (RatQ.zero_add _) (RatQ.qEq_refl _) hadd)
  · have hle1 : RatQ.abs q ≤q RatQ.one := by
      unfold RatQ.le RatQ.one RatQ.ofNat at h1 ⊢; dsimp only at h1 ⊢; omega
    have hj1 := pow_le_one_of_le_one habs0 hle1 j
    have hadd := RatQ.add_le_add (RatQ.le_refl RatQ.one) hpowk0
    exact RatQ.le_trans hj1 (RatQ.le_congr (RatQ.add_zero _) (RatQ.qEq_refl _) hadd)

def penaltyNat (q : RatQ) (k : Nat) : Nat :=
  (RatQ.add RatQ.one (boundU q k)).num.natAbs + 1

theorem one_add_boundU_le_penaltyNat (q : RatQ) (k : Nat) :
    RatQ.add RatQ.one (boundU q k) ≤q RatQ.ofNat (penaltyNat q k) := by
  let r := RatQ.add RatQ.one (boundU q k)
  have h0 : RatQ.zero ≤q RatQ.one := by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide
  have add_nonneg : ∀ {a b : RatQ}, RatQ.zero ≤q a → RatQ.zero ≤q b → RatQ.zero ≤q RatQ.add a b := by
    intro a b ha hb
    have h1 := RatQ.add_le_add ha hb
    exact RatQ.le_congr (RatQ.zero_add RatQ.zero) (RatQ.qEq_refl _) h1
  have hr0 : RatQ.zero ≤q r := by
    dsimp only [r]
    exact add_nonneg h0 (add_nonneg h0 (pow_nonneg_of_nonneg (RatQ.abs_nonneg q) k))
  have hrnum : 0 ≤ r.num := RatQ.nonneg_iff.mp hr0
  have hrden : 1 ≤ Int.ofNat r.den := by rw [RatQ.ofNat_eq]; have := r.den_pos; omega
  unfold penaltyNat RatQ.le RatQ.ofNat; dsimp only
  rw [RatQ.ofNat_one_eq, Int.mul_one, RatQ.ofNat_eq]
  have hna : r.num ≤ Int.ofNat r.num.natAbs := Int.le_natAbs
  have hna1 : r.num ≤ (r.num.natAbs : Int) + 1 := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hrden (by omega : 0 ≤ (r.num.natAbs : Int) + 1)
  rw [Int.mul_one] at hmul
  exact Int.le_trans hna1 hmul

def domThreshold (q : RatQ) (k : Nat) : Nat :=
  k + 2 * penaltyNat q k * k * choose (2 * k - 2) 2

private theorem qSum_penalty_eq {α : Type u} (p : α → Bool) (B : RatQ) (L : List α) :
    RatQ.qSum (L.map (fun x => if p x then B else RatQ.zero))
    ≈ RatQ.mul (RatQ.ofNat (L.filter p).length) B := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.filter_nil, List.length_nil, RatQ.qSum]
    unfold RatQ.qEq RatQ.mul RatQ.zero RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_zero_eq, RatQ.ofNat_one_eq, RatQ.ofNat_mul_eq, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, RatQ.qSum]
    cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact RatQ.qEq_trans (RatQ.add_congr (RatQ.qEq_refl _) ih) (RatQ.zero_add _)
    | true =>
      simp only [↓reduceIte, List.length_cons]
      apply RatQ.qEq_trans (RatQ.add_congr (RatQ.qEq_refl _) ih)
      unfold RatQ.qEq RatQ.add RatQ.mul RatQ.ofNat; dsimp only
      simp only [RatQ.ofNat_mul_eq, RatQ.ofNat_one_eq, Int.one_mul]
      have hlen : Int.ofNat ((xs.filter p).length + 1) = 1 + Int.ofNat (xs.filter p).length := by
        rw [RatQ.ofNat_eq, RatQ.ofNat_eq]; omega
      rw [hlen, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      have e1 : Int.ofNat (xs.filter p).length * B.num * Int.ofNat B.den * Int.ofNat B.den
              = Int.ofNat (xs.filter p).length * B.num * (Int.ofNat B.den * Int.ofNat B.den) := by ac_rfl
      have e2 : B.num * Int.ofNat B.den * Int.ofNat B.den
              = B.num * (Int.ofNat B.den * Int.ofNat B.den) := by ac_rfl
      rw [e1, e2]

/-- Mixed-Sign Domination Theorem (`(x - 1)(y - 1) < 0`):
    Whenever `1 ≤ k` and `m ≥ domThreshold q k`, the acyclic term `c_0(G, k)`
    dominates all cyclic terms combined, yielding:
    `(1/2) * choose m k ≤ P_{G, k}(q)` (denominator-free: `choose m k ≤ 2 * P_{G, k}(q)`). -/
theorem neg_region_domination_bound (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hk : 1 ≤ k) (hm : domThreshold q k ≤ G.edges.length) :
    RatQ.ofNat (choose G.edges.length k) ≤q RatQ.mul (RatQ.ofNat 2) (polyPk G k q) := by
  let m := G.edges.length
  let B := penaltyNat q k
  let C := (sublistsLen k G.edges).filter (fun A => decide (0 < nu G.n A))
  have hkm : k ≤ m := by
    have hle1 : k ≤ domThreshold q k := by unfold domThreshold; exact Nat.le_add_right _ _
    exact Nat.le_trans hle1 hm
  have hc_inj := simple_graph_cycle_injection_bound G k hk
  have hc_eq : C.length = ((sublistsLen k G.edges).filter (fun A => 0 < nu G.n A)).length := rfl
  have hmul_k : 2 * B * (k * C.length) ≤ k * choose m k := by
    have hkmc := k_mul_choose m k hk hkm
    rw [hkmc]
    have hstep1 : 2 * B * (k * C.length) ≤ 2 * B * k * choose (2 * k - 2) 2 * choose m (k - 1) := by
      have h1 := Nat.mul_le_mul_left (2 * B * k) hc_inj
      have e1 : 2 * B * (k * C.length) = 2 * B * k * C.length := by ac_rfl
      have e2 : 2 * B * k * (choose m (k - 1) * choose (2 * k - 2) 2)
              = 2 * B * k * choose (2 * k - 2) 2 * choose m (k - 1) := by ac_rfl
      rw [e1, ← e2]; exact h1
    have hthresh : 2 * B * k * choose (2 * k - 2) 2 ≤ m - k + 1 := by
      have hm' : k + 2 * B * k * choose (2 * k - 2) 2 ≤ m := hm
      omega
    exact Nat.le_trans hstep1 (Nat.mul_le_mul_right (choose m (k - 1)) hthresh)
  have h2Bc_le : 2 * B * C.length ≤ choose m k := by
    have h1 : k * (2 * B * C.length) ≤ k * choose m k := by
      have : k * (2 * B * C.length) = 2 * B * (k * C.length) := by ac_rfl
      rw [this]; exact hmul_k
    exact Nat.le_of_mul_le_mul_left h1 hk
  let pen : List Edge → RatQ := fun A => if decide (0 < nu G.n A) then RatQ.ofNat B else RatQ.zero
  have hpt : ∀ A ∈ sublistsLen k G.edges,
      RatQ.one ≤q RatQ.add (RatQ.pow q (nu G.n A)) (pen A) := by
    intro A hA
    by_cases hnu : 0 < nu G.n A
    · have hdec : decide (0 < nu G.n A) = true := decide_eq_true hnu
      simp only [pen, hdec, ↓reduceIte]
      have hAv := graph_valid_sublist hA
      have hnu_le : nu G.n A ≤ k := by
        rw [← mem_sublistsLen_length hA]
        exact nu_le_length hAv
      have habs : RatQ.abs (RatQ.pow q (nu G.n A)) ≤q boundU q k :=
        RatQ.le_congr (RatQ.qEq_symm (RatQ.abs_pow q (nu G.n A))) (RatQ.qEq_refl _)
          (pow_abs_le_boundU q hnu_le)
      have hneg : RatQ.neg (boundU q k) ≤q RatQ.pow q (nu G.n A) := by
        have h1 : RatQ.neg (RatQ.pow q (nu G.n A)) ≤q boundU q k :=
          RatQ.le_trans (RatQ.neg_le_abs_self _) habs
        unfold RatQ.le RatQ.neg at h1 ⊢; dsimp only at h1 ⊢
        rw [Int.neg_mul] at h1
        rw [Int.neg_mul]
        omega
      have hadd := RatQ.add_le_add hneg (one_add_boundU_le_penaltyNat q k)
      have hcancel : RatQ.add (RatQ.neg (boundU q k)) (RatQ.add RatQ.one (boundU q k)) ≈ RatQ.one := by
        unfold RatQ.qEq RatQ.add RatQ.neg RatQ.one RatQ.ofNat; dsimp only
        simp only [RatQ.ofNat_mul_eq, RatQ.ofNat_one_eq, Int.one_mul, Int.mul_one]
        rw [Int.add_mul, Int.neg_mul]
        have heq1 : -((boundU q k).num * Int.ofNat (boundU q k).den) +
                    (Int.ofNat (boundU q k).den * Int.ofNat (boundU q k).den + (boundU q k).num * Int.ofNat (boundU q k).den)
                  = Int.ofNat (boundU q k).den * Int.ofNat (boundU q k).den := by omega
        rw [heq1]
      exact RatQ.le_congr hcancel (RatQ.qEq_refl _) hadd
    · have hnu0 : nu G.n A = 0 := by omega
      simp only [pen, hnu0, RatQ.pow]
      have hd0 : decide (0 < 0) = false := rfl
      rw [hd0]
      exact RatQ.le_congr (RatQ.qEq_refl _) (RatQ.qEq_symm (RatQ.add_zero RatQ.one)) (RatQ.le_refl RatQ.one)
  have hsum := RatQ.qSum_le_qSum (fun _ => RatQ.one)
    (fun A => RatQ.add (RatQ.pow q (nu G.n A)) (pen A))
    (sublistsLen k G.edges) hpt
  have hsplit_sum : ∀ (f g : List Edge → RatQ) (L : List (List Edge)),
      RatQ.qSum (L.map (fun A => RatQ.add (f A) (g A)))
      ≈ RatQ.add (RatQ.qSum (L.map f)) (RatQ.qSum (L.map g)) := by
    intro f g L
    induction L with
    | nil => exact RatQ.qEq_symm (RatQ.add_zero RatQ.zero)
    | cons a as iha =>
      simp only [List.map_cons, RatQ.qSum]
      have h1 := RatQ.add_congr (RatQ.qEq_refl (RatQ.add (f a) (g a))) iha
      have h2 : RatQ.add (RatQ.add (f a) (g a)) (RatQ.add (RatQ.qSum (as.map f)) (RatQ.qSum (as.map g)))
              ≈ RatQ.add (RatQ.add (f a) (RatQ.qSum (as.map f))) (RatQ.add (g a) (RatQ.qSum (as.map g))) := by
        calc
          RatQ.add (RatQ.add (f a) (g a)) (RatQ.add (RatQ.qSum (as.map f)) (RatQ.qSum (as.map g)))
              ≈ RatQ.add (f a) (RatQ.add (g a) (RatQ.add (RatQ.qSum (as.map f)) (RatQ.qSum (as.map g)))) :=
                RatQ.add_assoc _ _ _
          _   ≈ RatQ.add (f a) (RatQ.add (RatQ.add (g a) (RatQ.qSum (as.map f))) (RatQ.qSum (as.map g))) :=
                RatQ.add_congr (RatQ.qEq_refl _) (RatQ.qEq_symm (RatQ.add_assoc _ _ _))
          _   ≈ RatQ.add (f a) (RatQ.add (RatQ.add (RatQ.qSum (as.map f)) (g a)) (RatQ.qSum (as.map g))) :=
                RatQ.add_congr (RatQ.qEq_refl _) (RatQ.add_congr (RatQ.add_comm _ _) (RatQ.qEq_refl _))
          _   ≈ RatQ.add (f a) (RatQ.add (RatQ.qSum (as.map f)) (RatQ.add (g a) (RatQ.qSum (as.map g)))) :=
                RatQ.add_congr (RatQ.qEq_refl _) (RatQ.add_assoc _ _ _)
          _   ≈ RatQ.add (RatQ.add (f a) (RatQ.qSum (as.map f))) (RatQ.add (g a) (RatQ.qSum (as.map g))) :=
                RatQ.qEq_symm (RatQ.add_assoc _ _ _)
      exact RatQ.qEq_trans h1 h2
  have hpen_sum := qSum_penalty_eq (fun A => decide (0 < nu G.n A)) (RatQ.ofNat B) (sublistsLen k G.edges)
  have hmul_nat : RatQ.mul (RatQ.ofNat C.length) (RatQ.ofNat B) ≈ RatQ.ofNat (C.length * B) := by
    unfold RatQ.qEq RatQ.mul RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_mul_eq, RatQ.ofNat_one_eq, Int.mul_one]
  have hconst := RatQ.qSum_const RatQ.one (sublistsLen k G.edges)
  have hlen : (sublistsLen k G.edges).length = choose m k := sublistsLen_length k G.edges
  have h1 : RatQ.ofNat (choose m k) ≈ RatQ.mul (RatQ.ofNat (sublistsLen k G.edges).length) RatQ.one := by
    rw [hlen]; exact RatQ.qEq_symm (RatQ.mul_one _)
  have hmain1 : RatQ.ofNat (choose m k) ≤q RatQ.add (polyPk G k q) (RatQ.ofNat (C.length * B)) := by
    have hrhs := RatQ.qEq_trans (hsplit_sum (fun A => RatQ.pow q (nu G.n A)) pen (sublistsLen k G.edges))
      (RatQ.add_congr (RatQ.qEq_refl _) (RatQ.qEq_trans hpen_sum hmul_nat))
    exact RatQ.le_congr (RatQ.qEq_trans hconst (RatQ.qEq_symm h1)) hrhs hsum
  have h2nonneg : RatQ.zero ≤q RatQ.ofNat 2 := by unfold RatQ.le RatQ.zero RatQ.ofNat; decide
  have hmain2 := RatQ.mul_le_mul_of_nonneg_left h2nonneg hmain1
  have hdist : RatQ.mul (RatQ.ofNat 2) (RatQ.add (polyPk G k q) (RatQ.ofNat (C.length * B)))
             ≈ RatQ.add (RatQ.mul (RatQ.ofNat 2) (polyPk G k q)) (RatQ.ofNat (2 * B * C.length)) := by
    have hmul2 : RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat (C.length * B)) ≈ RatQ.ofNat (2 * B * C.length) := by
      unfold RatQ.qEq RatQ.mul RatQ.ofNat; dsimp only
      rw [RatQ.ofNat_mul_eq, RatQ.ofNat_one_eq, Int.mul_one]
      ac_rfl
    exact RatQ.qEq_trans (RatQ.mul_add _ _ _) (RatQ.add_congr (RatQ.qEq_refl _) hmul2)
  have h2ch : RatQ.mul (RatQ.ofNat 2) (RatQ.ofNat (choose m k)) ≈ RatQ.add (RatQ.ofNat (choose m k)) (RatQ.ofNat (choose m k)) := by
    unfold RatQ.qEq RatQ.mul RatQ.add RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_one_eq, Int.mul_one, Int.mul_one, Int.mul_one, RatQ.ofNat_eq]
    omega
  have hbc_q : RatQ.ofNat (2 * B * C.length) ≤q RatQ.ofNat (choose m k) := by
    unfold RatQ.le RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_one_eq, Int.mul_one, Int.mul_one, RatQ.ofNat_eq, RatQ.ofNat_eq]
    omega
  have hcomb := RatQ.le_trans (RatQ.le_congr h2ch hdist hmain2)
    (RatQ.add_le_add (RatQ.le_refl _) hbc_q)
  have hcomb' : RatQ.add (RatQ.ofNat (choose m k)) (RatQ.ofNat (choose m k))
              ≤q RatQ.add (RatQ.ofNat (choose m k)) (RatQ.mul (RatQ.ofNat 2) (polyPk G k q)) :=
    RatQ.le_congr (RatQ.qEq_refl _) (RatQ.add_comm _ _) hcomb
  exact RatQ.le_of_add_le_add_left hcomb'

theorem neg_region_polyPk_pos (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hk : 1 ≤ k) (hm : domThreshold q k ≤ G.edges.length) :
    RatQ.zero <q polyPk G k q := by
  have hkm : k ≤ G.edges.length := by
    have h1 : k ≤ domThreshold q k := by unfold domThreshold; exact Nat.le_add_right _ _
    exact Nat.le_trans h1 hm
  have hc : 0 < choose G.edges.length k := choose_pos hkm
  have hdom := neg_region_domination_bound G k q hk hm
  unfold RatQ.le RatQ.mul RatQ.ofNat at hdom
  dsimp only at hdom
  have h2eq : Int.ofNat 2 = 2 := rfl
  rw [RatQ.ofNat_one_eq, RatQ.ofNat_mul_eq, RatQ.ofNat_one_eq, Int.one_mul, Int.mul_one, h2eq] at hdom
  have hc1 : (1 : Int) ≤ Int.ofNat (choose G.edges.length k) := by rw [RatQ.ofNat_eq]; omega
  have hdpos : (1 : Int) ≤ Int.ofNat (polyPk G k q).den := by
    rw [RatQ.ofNat_eq]; have := (polyPk G k q).den_pos; omega
  have hmul_pos : 1 ≤ Int.ofNat (choose G.edges.length k) * Int.ofNat (polyPk G k q).den := by
    calc
      1 = 1 * 1 := by decide
      _ ≤ Int.ofNat (choose G.edges.length k) * Int.ofNat (polyPk G k q).den :=
          Int.mul_le_mul hc1 hdpos (by decide) (by omega)
  unfold RatQ.lt RatQ.zero RatQ.ofNat; dsimp only
  rw [RatQ.ofNat_one_eq, RatQ.ofNat_zero_eq, Int.zero_mul, Int.mul_one]
  omega

theorem neg_region_exact_sign (G : SimpleGraph) (k : Nat) (x y : RatQ)
    (hu : (RatQ.sub x RatQ.one).num ≠ 0) (hk : 1 ≤ k)
    (hm : domThreshold (RatQ.mul (RatQ.sub x RatQ.one) (RatQ.sub y RatQ.one)) k ≤ G.edges.length) :
    let u := RatQ.sub x RatQ.one
    let cE := compCount G.n G.edges
    RatQ.sgn (tuttek G k x y) = RatQ.sgn (RatQ.zpow u hu ((G.n : Int) - (cE : Int) - (k : Int))) := by
  intro u cE
  have hfact := tutte_hyperbola_factorization G k x y hu
  have hpos := neg_region_polyPk_pos G k (RatQ.mul u (RatQ.sub y RatQ.one)) hk hm
  have hsgn_pos : RatQ.sgn (polyPk G k (RatQ.mul u (RatQ.sub y RatQ.one))) = 1 := by
    have hnum : 0 < (polyPk G k (RatQ.mul u (RatQ.sub y RatQ.one))).num := RatQ.pos_iff.mp hpos
    unfold RatQ.sgn; simp [hnum]
  rw [sgn_congr_of_qEq hfact, RatQ.sgn_mul, hsgn_pos, Int.mul_one]

/-- Mixed-Sign Second-Moment Bound (denominator-free):
    For `1 ≤ k` and `m ≥ domThreshold q k`,
    `choose m k * ∑ q^{2 ν(A)} ≤ 4 * boundU(q, k)^2 * (P_{G, k}(q))^2`. -/
theorem neg_region_second_moment_bound (G : SimpleGraph) (k : Nat) (q : RatQ)
    (hk : 1 ≤ k) (hm : domThreshold q k ≤ G.edges.length) :
    let m := G.edges.length
    let U := boundU q k
    let sqSum := RatQ.qSum ((sublistsLen k G.edges).map (fun A => RatQ.pow q (2 * nu G.n A)))
    RatQ.mul (RatQ.ofNat (choose m k)) sqSum ≤q
      RatQ.mul (RatQ.ofNat 4) (RatQ.mul (RatQ.pow U 2) (RatQ.mul (polyPk G k q) (polyPk G k q))) := by
  intro m U sqSum
  have h0 : RatQ.zero ≤q RatQ.one := by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide
  have hU0 : RatQ.zero ≤q U :=
    RatQ.add_le_add h0 (pow_nonneg_of_nonneg (RatQ.abs_nonneg q) k)
  have hU2_0 : RatQ.zero ≤q RatQ.pow U 2 := pow_nonneg_of_nonneg hU0 2
  have hterm : ∀ A ∈ sublistsLen k G.edges, RatQ.pow q (2 * nu G.n A) ≤q RatQ.pow U 2 := by
    intro A hA
    have hAv := graph_valid_sublist hA
    have hnu_le : nu G.n A ≤ k := by
      rw [← mem_sublistsLen_length hA]
      exact nu_le_length hAv
    have hle_abs := RatQ.le_abs_self (RatQ.pow q (2 * nu G.n A))
    have hsplit : 2 * nu G.n A = nu G.n A + nu G.n A := by omega
    have habs_eq : RatQ.abs (RatQ.pow q (2 * nu G.n A))
                 ≈ RatQ.mul (RatQ.pow (RatQ.abs q) (nu G.n A)) (RatQ.pow (RatQ.abs q) (nu G.n A)) := by
      calc
        RatQ.abs (RatQ.pow q (2 * nu G.n A))
            ≈ RatQ.pow (RatQ.abs q) (2 * nu G.n A) := RatQ.abs_pow q _
        _   = RatQ.pow (RatQ.abs q) (nu G.n A + nu G.n A) := by rw [hsplit]
        _   ≈ RatQ.mul (RatQ.pow (RatQ.abs q) (nu G.n A)) (RatQ.pow (RatQ.abs q) (nu G.n A)) :=
              RatQ.pow_add (RatQ.abs q) _ _
    have hpow0 : RatQ.zero ≤q RatQ.pow (RatQ.abs q) (nu G.n A) := pow_nonneg_of_nonneg (RatQ.abs_nonneg q) _
    have hleU := pow_abs_le_boundU q hnu_le
    have hmul : RatQ.mul (RatQ.pow (RatQ.abs q) (nu G.n A)) (RatQ.pow (RatQ.abs q) (nu G.n A))
              ≤q RatQ.mul U U :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hpow0 hleU)
        (RatQ.mul_le_mul_of_nonneg_right hU0 hleU)
    have hU2_eq : RatQ.pow U 2 ≈ RatQ.mul U U := by
      unfold RatQ.pow; exact RatQ.mul_congr (RatQ.qEq_refl U) (RatQ.mul_one U)
    exact RatQ.le_trans hle_abs (RatQ.le_congr (RatQ.qEq_symm habs_eq) (RatQ.qEq_symm hU2_eq) hmul)
  have hsum : sqSum ≤q RatQ.mul (RatQ.ofNat (choose m k)) (RatQ.pow U 2) := by
    have hs := RatQ.qSum_le_qSum (fun A => RatQ.pow q (2 * nu G.n A)) (fun _ => RatQ.pow U 2)
      (sublistsLen k G.edges) hterm
    have hc := RatQ.qSum_const (RatQ.pow U 2) (sublistsLen k G.edges)
    rw [sublistsLen_length] at hc
    exact RatQ.le_congr (RatQ.qEq_refl _) hc hs
  have hch0 : RatQ.zero ≤q RatQ.ofNat (choose m k) := by
    unfold RatQ.le RatQ.zero RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_one_eq, RatQ.ofNat_zero_eq, Int.zero_mul, Int.mul_one, RatQ.ofNat_eq]
    omega
  have hstep1 := RatQ.mul_le_mul_of_nonneg_left hch0 hsum
  have hdom := neg_region_domination_bound G k q hk hm
  have hP0 : RatQ.zero ≤q polyPk G k q := RatQ.lt_le (neg_region_polyPk_pos G k q hk hm)
  have h2P0 : RatQ.zero ≤q RatQ.mul (RatQ.ofNat 2) (polyPk G k q) :=
    RatQ.le_trans hch0 hdom
  have hch_sq : RatQ.mul (RatQ.ofNat (choose m k)) (RatQ.ofNat (choose m k))
              ≤q RatQ.mul (RatQ.ofNat 4) (RatQ.mul (polyPk G k q) (polyPk G k q)) := by
    have hsq1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hch0 hdom)
      (RatQ.mul_le_mul_of_nonneg_right h2P0 hdom)
    have h4eq : RatQ.mul (RatQ.mul (RatQ.ofNat 2) (polyPk G k q)) (RatQ.mul (RatQ.ofNat 2) (polyPk G k q))
              ≈ RatQ.mul (RatQ.ofNat 4) (RatQ.mul (polyPk G k q) (polyPk G k q)) := by
      unfold RatQ.qEq RatQ.mul RatQ.ofNat; dsimp only
      simp only [RatQ.ofNat_eq, Nat.one_mul]
      calc
        ((2 : Int) * (polyPk G k q).num * ((2 : Int) * (polyPk G k q).num)) * ((polyPk G k q).den * (polyPk G k q).den : Int)
            = ((2 : Int) * 2) * ((polyPk G k q).num * (polyPk G k q).num) * ((polyPk G k q).den * (polyPk G k q).den : Int) := by ac_rfl
        _   = (4 : Int) * ((polyPk G k q).num * (polyPk G k q).num) * ((polyPk G k q).den * (polyPk G k q).den : Int) := rfl
    exact RatQ.le_congr (RatQ.qEq_refl _) h4eq hsq1
  have hstep2 := RatQ.mul_le_mul_of_nonneg_left hU2_0 hch_sq
  have hl_eq : RatQ.mul (RatQ.ofNat (choose m k)) (RatQ.mul (RatQ.ofNat (choose m k)) (RatQ.pow U 2))
             ≈ RatQ.mul (RatQ.pow U 2) (RatQ.mul (RatQ.ofNat (choose m k)) (RatQ.ofNat (choose m k))) := by
    unfold RatQ.qEq RatQ.mul; dsimp only; simp only [RatQ.ofNat_mul_eq]; ac_rfl
  have hr_eq : RatQ.mul (RatQ.pow U 2) (RatQ.mul (RatQ.ofNat 4) (RatQ.mul (polyPk G k q) (polyPk G k q)))
             ≈ RatQ.mul (RatQ.ofNat 4) (RatQ.mul (RatQ.pow U 2) (RatQ.mul (polyPk G k q) (polyPk G k q))) := by
    unfold RatQ.qEq RatQ.mul; dsimp only; simp only [RatQ.ofNat_mul_eq]; ac_rfl
  exact RatQ.le_trans hstep1 (RatQ.le_congr (RatQ.qEq_symm hl_eq) hr_eq hstep2)

/-! ### Part 4C: Classical Tutte Decomposition (`#BIS` Hardness Reduction for `q > 2`) -/

def allSubsets {α : Type u} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allSubsets xs).map (x :: ·) ++ allSubsets xs

def tutteClassical (G : SimpleGraph) (x y : RatQ) : RatQ :=
  let cE := compCount G.n G.edges
  let u := RatQ.sub x RatQ.one
  let v := RatQ.sub y RatQ.one
  RatQ.qSum ((allSubsets G.edges).map (fun A =>
    RatQ.mul (RatQ.pow u (compCount G.n A - cE)) (RatQ.pow v (nu G.n A))))

theorem qSum_append (L₁ L₂ : List RatQ) :
    RatQ.qSum (L₁ ++ L₂) ≈ RatQ.add (RatQ.qSum L₁) (RatQ.qSum L₂) := by
  induction L₁ with
  | nil => exact RatQ.qEq_symm (RatQ.zero_add _)
  | cons a as ih =>
    simp only [List.cons_append, RatQ.qSum]
    exact RatQ.qEq_trans (RatQ.add_congr (RatQ.qEq_refl a) ih) (RatQ.qEq_symm (RatQ.add_assoc _ _ _))

theorem qSum_filter_eq_sublistsLen (f : List Edge → RatQ) :
    ∀ (k : Nat) (L : List Edge),
      RatQ.qSum (((allSubsets L).filter (fun A => decide (A.length = k))).map f)
      ≈ RatQ.qSum ((sublistsLen k L).map f)
  | 0, [] => by simp [allSubsets, sublistsLen]; exact RatQ.qEq_refl _
  | k + 1, [] => by simp [allSubsets, sublistsLen]; exact RatQ.qEq_refl _
  | 0, x :: xs => by
    simp only [allSubsets, sublistsLen, List.filter_append]
    have hnone : ((allSubsets xs).map (x :: ·)).filter (fun A => decide (A.length = 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro A hA
      rcases List.mem_map.mp hA with ⟨B, _, rfl⟩
      simp
    rw [hnone, List.nil_append]
    have hs0 : sublistsLen 0 xs = [[]] := by cases xs <;> rfl
    simpa [hs0] using qSum_filter_eq_sublistsLen f 0 xs
  | k + 1, x :: xs => by
    simp only [allSubsets, sublistsLen, List.filter_append, List.map_append]
    have hmap_fil : ((allSubsets xs).map (x :: ·)).filter (fun A => decide (A.length = k + 1))
                  = ((allSubsets xs).filter (fun B => decide (B.length = k))).map (x :: ·) := by
      clear qSum_filter_eq_sublistsLen
      induction allSubsets xs with
      | nil => rfl
      | cons B Bs ihB =>
        simp only [List.map_cons, List.filter_cons, List.length_cons]
        have hdec : decide (B.length + 1 = k + 1) = decide (B.length = k) := by
          by_cases h : B.length = k <;> simp [h]
        simp only [hdec]
        cases hdb : decide (B.length = k) <;> simp [ihB]
    rw [hmap_fil]
    have hleft : RatQ.qSum ((((allSubsets xs).filter (fun B => decide (B.length = k))).map (x :: ·)).map f)
               ≈ RatQ.qSum (((sublistsLen k xs).map (x :: ·)).map f) := by
      rw [List.map_map, List.map_map]
      exact qSum_filter_eq_sublistsLen (fun B => f (x :: B)) k xs
    have hright := qSum_filter_eq_sublistsLen f (k + 1) xs
    exact RatQ.qEq_trans (qSum_append _ _)
      (RatQ.qEq_trans (RatQ.add_congr hleft hright) (RatQ.qEq_symm (qSum_append _ _)))

private theorem filter_le_eq_filter {m k : Nat} (hkm : k ≤ m) :
    ∀ (L : List (List Edge)),
      (L.filter (fun A => decide (A.length ≤ m))).filter (fun A => decide (A.length = k)) =
      L.filter (fun A => decide (A.length = k))
  | [] => rfl
  | A :: As => by
    simp only [List.filter_cons]
    by_cases hAm : A.length ≤ m
    · simp only [decide_eq_true hAm, ↓reduceIte, List.filter_cons]
      by_cases hAk : A.length = k
      · simp only [decide_eq_true hAk, ↓reduceIte, filter_le_eq_filter hkm As]
      · simp only [decide_eq_false hAk, Bool.false_eq_true, ↓reduceIte, filter_le_eq_filter hkm As]
    · have hne : A.length ≠ k := by omega
      simp only [decide_eq_false hAm, Bool.false_eq_true, ↓reduceIte, decide_eq_false hne, filter_le_eq_filter hkm As]

private theorem qSum_allSubsets_split (f : List Edge → RatQ) :
    ∀ (m : Nat) (L : List (List Edge)),
      (∀ A ∈ L, A.length ≤ m) →
      RatQ.qSum (L.map f) ≈
        RatQ.qSum ((List.range (m + 1)).map (fun k =>
          RatQ.qSum ((L.filter (fun A => decide (A.length = k))).map f))) := by
  intro m
  induction m with
  | zero =>
    intro L hL
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton, RatQ.qSum]
    have hfil : L.filter (fun A => decide (A.length = 0)) = L := by
      apply List.filter_eq_self.mpr
      intro A hA
      have h0 : A.length = 0 := Nat.eq_zero_of_le_zero (hL A hA)
      simp [h0]
    rw [hfil]
    exact RatQ.qEq_symm (RatQ.add_zero _)
  | succ m ihm =>
    intro L hL
    have hpart : RatQ.qSum (L.map f) ≈
        RatQ.add (RatQ.qSum ((L.filter (fun A => decide (A.length ≤ m))).map f))
                 (RatQ.qSum ((L.filter (fun A => decide (A.length = m + 1))).map f)) := by
      clear ihm
      induction L with
      | nil => exact RatQ.qEq_symm (RatQ.add_zero RatQ.zero)
      | cons A As ihA =>
        have hAs : ∀ B ∈ As, B.length ≤ m + 1 := fun B hB => hL B (List.mem_cons_of_mem A hB)
        have ihA' := ihA hAs
        have hA := hL A List.mem_cons_self
        simp only [List.filter_cons, List.map_cons, RatQ.qSum]
        by_cases hm : A.length ≤ m
        · have hne : A.length ≠ m + 1 := by omega
          simp only [decide_eq_true hm, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, RatQ.qSum]
          exact RatQ.qEq_trans (RatQ.add_congr (RatQ.qEq_refl (f A)) ihA') (RatQ.qEq_symm (RatQ.add_assoc _ _ _))
        · have heq : A.length = m + 1 := by omega
          have hnf : ¬ (A.length ≤ m) := hm
          simp only [decide_eq_false hnf, decide_eq_true heq, Bool.false_eq_true, ↓reduceIte, List.map_cons, RatQ.qSum]
          have h1 := RatQ.add_congr (RatQ.qEq_refl (f A)) ihA'
          have h2 : RatQ.add (f A) (RatQ.add (RatQ.qSum ((As.filter (fun B => decide (B.length ≤ m))).map f))
                      (RatQ.qSum ((As.filter (fun B => decide (B.length = m + 1))).map f)))
                  ≈ RatQ.add (RatQ.qSum ((As.filter (fun B => decide (B.length ≤ m))).map f))
                      (RatQ.add (f A) (RatQ.qSum ((As.filter (fun B => decide (B.length = m + 1))).map f))) := by
            calc
              _ ≈ RatQ.add (RatQ.add (f A) (RatQ.qSum ((As.filter (fun B => decide (B.length ≤ m))).map f)))
                    (RatQ.qSum ((As.filter (fun B => decide (B.length = m + 1))).map f)) := RatQ.qEq_symm (RatQ.add_assoc _ _ _)
              _ ≈ RatQ.add (RatQ.add (RatQ.qSum ((As.filter (fun B => decide (B.length ≤ m))).map f)) (f A))
                    (RatQ.qSum ((As.filter (fun B => decide (B.length = m + 1))).map f)) := RatQ.add_congr (RatQ.add_comm _ _) (RatQ.qEq_refl _)
              _ ≈ _ := RatQ.add_assoc _ _ _
          exact RatQ.qEq_trans h1 h2
    have hL1 : ∀ A ∈ L.filter (fun A => decide (A.length ≤ m)), A.length ≤ m := fun A hA => by
      have := (List.mem_filter.mp hA).2; simpa using this
    have ih1 := ihm (L.filter (fun A => decide (A.length ≤ m))) hL1
    have ih1' : RatQ.qSum ((L.filter (fun A => decide (A.length ≤ m))).map f)
              ≈ RatQ.qSum ((List.range (m + 1)).map (fun k => RatQ.qSum ((L.filter (fun A => decide (A.length = k))).map f))) := by
      refine RatQ.qEq_trans ih1 (RatQ.qSum_map_congr _ _ (List.range (m + 1)) ?_)
      intro k hk
      have hkm : k ≤ m := by have := List.mem_range.mp hk; omega
      rw [filter_le_eq_filter hkm L]
      exact RatQ.qEq_refl _
    have hr : List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
    rw [hr, List.map_append, List.map_singleton]
    have hsing : ∀ z : RatQ, RatQ.qSum [z] ≈ z := fun z => RatQ.add_zero z
    have hRHS : RatQ.add (RatQ.qSum ((List.range (m + 1)).map (fun k => RatQ.qSum ((L.filter (fun A => decide (A.length = k))).map f))))
                         (RatQ.qSum ((L.filter (fun A => decide (A.length = m + 1))).map f))
              ≈ RatQ.qSum ((List.range (m + 1)).map (fun k => RatQ.qSum ((L.filter (fun A => decide (A.length = k))).map f)) ++
                           [RatQ.qSum ((L.filter (fun A => decide (A.length = m + 1))).map f)]) := by
      refine RatQ.qEq_trans (RatQ.add_congr (RatQ.qEq_refl _) (RatQ.qEq_symm (hsing _))) ?_
      exact RatQ.qEq_symm (qSum_append _ _)
    exact RatQ.qEq_trans hpart (RatQ.qEq_trans (RatQ.add_congr ih1' (RatQ.qEq_refl _)) hRHS)

private theorem mem_allSubsets_length_le : ∀ {L A : List Edge},
    A ∈ allSubsets L → A.length ≤ L.length
  | [], A, h => by simp [allSubsets] at h; rw [h]; exact Nat.le_refl 0
  | x :: xs, A, h => by
    simp only [allSubsets, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨B, hB, rfl⟩
      simp only [List.length_cons]
      exact Nat.succ_le_succ (mem_allSubsets_length_le hB)
    | inr h2 =>
      exact Nat.le_trans (mem_allSubsets_length_le h2) (Nat.le_succ _)

/-- Partition of the classical Tutte polynomial by edge-subset size:
    `T_G(x, y) = ∑_{k=0}^{|E|} T^k_G(x, y)`. -/
theorem tutte_classical_partition (G : SimpleGraph) (x y : RatQ) :
    tutteClassical G x y ≈
      RatQ.qSum ((List.range (G.edges.length + 1)).map (fun k => tuttek G k x y)) := by
  unfold tutteClassical tuttek
  let cE := compCount G.n G.edges
  let u := RatQ.sub x RatQ.one
  let v := RatQ.sub y RatQ.one
  let f : List Edge → RatQ := fun A => RatQ.mul (RatQ.pow u (compCount G.n A - cE)) (RatQ.pow v (nu G.n A))
  have hsplit := qSum_allSubsets_split f G.edges.length (allSubsets G.edges)
    (fun _ hA => mem_allSubsets_length_le hA)
  refine RatQ.qEq_trans hsplit ?_
  apply RatQ.qSum_map_congr
  intro k _
  exact qSum_filter_eq_sublistsLen f k G.edges

/-- Non-negativity of every `T^k_G(x, y)` in the positive quadrant `x ≥ 1, y ≥ 1`:
    Summing FPRAS outputs for `k = 0..|E|` incurs no sign cancellation. -/
theorem tuttek_nonneg_of_one_le (G : SimpleGraph) (k : Nat) (x y : RatQ)
    (hx : RatQ.one ≤q x) (hy : RatQ.one ≤q y) :
    RatQ.zero ≤q tuttek G k x y := by
  have hu : RatQ.zero ≤q RatQ.sub x RatQ.one := RatQ.sub_nonneg_of_le hx
  have hv : RatQ.zero ≤q RatQ.sub y RatQ.one := RatQ.sub_nonneg_of_le hy
  unfold tuttek
  have hz := RatQ.qSum_const RatQ.zero (sublistsLen k G.edges)
  have hz0 : RatQ.zero ≈ RatQ.mul (RatQ.ofNat (sublistsLen k G.edges).length) RatQ.zero := by
    unfold RatQ.qEq RatQ.mul RatQ.zero RatQ.ofNat; dsimp only
    rw [RatQ.ofNat_zero_eq, RatQ.ofNat_one_eq, Int.zero_mul, Int.mul_zero, Int.zero_mul]
  have hle := RatQ.qSum_le_qSum (fun _ => RatQ.zero)
    (fun A => RatQ.mul (RatQ.pow (RatQ.sub x RatQ.one) (compCount G.n A - compCount G.n G.edges))
      (RatQ.pow (RatQ.sub y RatQ.one) (nu G.n A)))
    (sublistsLen k G.edges)
    (fun A _ => by
      have hp1 := pow_nonneg_of_nonneg hu (compCount G.n A - compCount G.n G.edges)
      have hp2 := pow_nonneg_of_nonneg hv (nu G.n A)
      have h0mul : RatQ.zero ≤q RatQ.mul (RatQ.pow (RatQ.sub x RatQ.one) (compCount G.n A - compCount G.n G.edges)) RatQ.zero := by
        unfold RatQ.le RatQ.mul RatQ.zero RatQ.ofNat; dsimp only
        rw [RatQ.ofNat_zero_eq, Int.mul_zero, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0
      exact RatQ.le_trans h0mul (RatQ.mul_le_mul_of_nonneg_left hp1 hp2))
  exact RatQ.le_congr (RatQ.qEq_trans hz (RatQ.qEq_symm hz0)) (RatQ.qEq_refl _) hle

end ParamTutteDichotomy


