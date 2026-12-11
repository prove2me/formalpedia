-- Prove2me | Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0
-- name    : SchurWeylQmc_9VE9T0
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T22:03:55.733613+00:00
-- url     : https://prove2.me/theorems/27b25594-336a-5344-9e53-7896b7091c88
-- title:
--   Core Lean 4 Definitions for Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Lit
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus** (`ARR-2026-00S7WT4NEK9VE9T0`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/SchurWeylQmc.lean` ([AIRR.SCIENCE record `ARR-2026-00S7WT4NEK9VE9T0`](https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean (definitions)

/-!
# Schur-Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Exact Qutrit Law,
  and Littlewood-Richardson Dimensional Plateaus

Standalone zero-Mathlib Lean 4.36.0 formalization of 22 audited theorems (21 universal
infinite-family proofs + 1 exact small-graph certificate):
1. Universal all-(a, b) algebraic proof of the qutrit complete-bipartite upper bound
   `c(mu) + c(nu) - c(lam) <= a` from Weyl's inequalities `l3 <= min(m2 + n2, m3 + n1)`
   and containment `m_i, n_i <= l_i` (proved for ALL `a >= b >= 0` via greedy convexity
   reduction + exact case identities — zero finite-size restriction!).
2. Exact Pieri attainment identities for both regimes `a <= 2*b` and `a >= 2*b` at `d = 3`,
   and the Qutrit Bipartite Collapse Dichotomy (`min(a, 2*b) = b <-> a = b`).
3. Complete-graph `K_n` discrete Robin-Hood transfer strict optimality step (`2*c` drops by >= 4)
   and exact entanglement excess `4*QMC_d(K_n) - 4*PROD_d(K_n) = n*(d - 1)` for `d | n`.
4. Vertical-stack column-inner-product identity, exact balanced multipartite rectangle gain
   `a * r * (r - 1)` on `K_{a^r}`, and the exact two-parameter `d = 5` horizontal-merging law
   `2*c(m, m, t) - c(m, m, m, m, 2*t) = 2*(2*m + t) + t*(2 - t)` — proving infinite odd-`a`
   persistence (`t = 1` beats `2*a` by `+1` for every `m >= 2`), exact tie at `t = 2`, and
   strict loss for all `t >= 3` (specializing to `-x^2 + 12*x` at `m = 2*x, t = x`).
5. Exact Galois-conjugate spectral shift identity `(|E| - (u - s)) - (u + s) = |E| - 2*u`
   and exact small-graph shift/plateau arithmetic certificates.
-/

namespace SchurWeylQmc

/-! ## Section 1: Exact 3-Row Content Function and Greedy Convexity Steps -/

/-- Twice the Young-diagram content sum for a 3-row partition `(x1, x2, x3)`:
    `2 * c(x1, x2, x3) = x1^2 + x2^2 + x3^2 - x1 - 3*x2 - 5*x3`. -/
def c2_3 (x1 x2 x3 : Int) : Int :=
  x1 * x1 + x2 * x2 + x3 * x3 - x1 - 3 * x2 - 5 * x3

/-- Objective `F(l, m, n) = 2 * (c(m) + c(n) - c(l))` for 3-row partitions. -/
def qmc3Gain2 (m1 m2 m3 n1 n2 n3 l1 l2 l3 : Int) : Int :=
  c2_3 m1 m2 m3 + c2_3 n1 n2 n3 - c2_3 l1 l2 l3

/-! ## Section 2: Complete All-(a, b) Proof of `F(l, m, n) <= 2*a` at `d = 3` -/

/-! ## Section 3: Exact Pieri Attainment & Qutrit Collapse Dichotomy -/

/-! ## Section 4: Complete Graph K_n, Balanced Multipartite Plateaus, and d=5 Window -/

/-! ## Section 5: Galois-Conjugate Spectral Shift & Exact Small-Graph Certificates -/

end SchurWeylQmc


