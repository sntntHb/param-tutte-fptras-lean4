# Complete Parameterized Approximation Complexity Classification of $`T^k_G(x, y)`$ (`ORB-PHYS-77` / `ARXC-30110`)

[![Verify Lean 4](https://github.com/sntntHb/param-tutte-fptras-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/param-tutte-fptras-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24704062.svg)](https://doi.org/10.5281/zenodo.24704062)
[![Unsolved Science PR #3146](https://img.shields.io/badge/unsolved--science-PR%20%233146-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3146)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24704062](https://doi.org/10.5281/zenodo.24704062) ([Record 24704062](https://zenodo.org/records/24704062))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24704061](https://doi.org/10.5281/zenodo.24704061)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper completing the parameterized sign-plus-magnitude approximation complexity (**FPTRAS**) classification of the parameterized Tutte polynomial
$$T^k_G(x, y) = \sum_{A \in \binom{E(G)}{k}} (x-1)^{k(A)-k(E(G))}\,(y-1)^{k(A)+k-|V(G)|}$$
across every rational pair $`(x, y) \in \mathbb{Q}^2`$ with $`(x-1)(y-1) \notin [0, 1]`$ (**ORB-PHYS-77**, OpenProblemBench `ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), resolving the open region left by Roth, Schmitt, and Wellnitz (ICALP 2021).

---

## Main Theorems Verified in Lean 4

In [`ParamTutteDichotomy.lean`](ParamTutteDichotomy.lean) (2,842 lines, 592 audited declarations, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Hyperbola Factorization & Scaling (`tutte_hyperbola_factorization`, `tutte_same_hyperbola_scaling`):**
  With nullity $`\nu(A) = k(A) + k - n \in \{0, \dots, k\}`$ and $`q = (x-1)(y-1) \neq 0`$,
  $$T^k_G(x, y) = (x - 1)^{n - k(E) - k} P_{G, k}(q), \qquad P_{G, k}(q) = \sum_{A \in \binom{E}{k}} q^{\nu(A)}.$$
- **Positive Region $`q > 1`$ (`pos_region_polyPk_lower`, `pos_region_exact_sign`, `pos_region_second_moment_bound`):**
  For $`k \le m`$, $`1 \le q^{\nu(A)} \le q^k`$ gives $`P_{G, k}(q) \ge \binom{m}{k} > 0`$, deterministic exact sign, and relative variance $`\mathbb{E}[X^2]/\mathbb{E}[X]^2 \le q^k`$, yielding an unconditional median-of-means **FPTRAS**.
- **Mixed-Sign Region $`q < 0`$ (`simple_graph_cycle_injection_bound`, `neg_region_domination_bound`, `neg_region_exact_sign`, `neg_region_second_moment_bound`):**
  Constructive leaf-stripping proves $`c_{\ge 1}(G, k) \le \binom{m}{k-1}\binom{2k-2}{2}`$ on every simple graph. Above $`m_0(q, k) = k + 2(2 + |q|^k) k \binom{2k-2}{2}`$, acyclic subsets dominate ($`P_{G, k}(q) \ge \frac{1}{2}\binom{m}{k} > 0`$) with relative second moment $`\le 4(1 + |q|^k)^2`$; below $`m_0(q, k)`$, exact $`\binom{E}{k}`$ enumeration runs in FPT time. Thus **every rational point $`(x, y) \in \mathbb{Q}^2`$ admits an unconditional FPTRAS**.
- **Auxiliary Non-Parameterized FPRAS Hardness for $`q > 2`$ (`tutte_classical_partition`, `tuttek_nonneg_of_one_le`):**
  Same-hyperbola scaling to $`(2, 1+q)`$ and $`T_G(2, 1+q) = \sum_{k=0}^m T^k_G(2, 1+q)`$ rule out an FPRAS for $`q > 2`$ unless $`\mathsf{\#BIS}`$ admits an FPRAS.

---

## Repository Contents

- [`ParamTutteDichotomy.lean`](ParamTutteDichotomy.lean) — Pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier covering exact identities, hyperbola scaling, Ising identity, cycle injection bounds across 14 graphs & 10 points, $`K_{11}`$ domination, and end-to-end FPTRAS runs.
- [`paper/param_tutte_fptras.tex`](paper/param_tutte_fptras.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean ParamTutteDichotomy.lean
python verify_all.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
