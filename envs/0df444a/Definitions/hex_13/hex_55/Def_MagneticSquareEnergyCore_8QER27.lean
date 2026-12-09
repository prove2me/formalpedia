-- Prove2me | Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27
-- name    : MagneticSquareEnergyCore_8QER27
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T06:33:35.844577+00:00
-- url     : https://prove2.me/theorems/1355b8e5-4435-5300-8eff-efe078334936
-- title:
--   Core Lean 4 Definitions for Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration S
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation** (`ARR-2026-79FFJPHXJX8QER27`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MagneticSquareEnergyCore.lean` ([AIRR.SCIENCE record `ARR-2026-79FFJPHXJX8QER27`](https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean (definitions)

/-!
  MagneticSquareEnergyCore.lean
  Frontier F58 (ARR-2026-79FFJPHXJX8QER27) — Standalone Mathlib-Free Constructive Lean 4.36.0 Core.

  Compiled with `lean -DwarningAsError=true`.
  Zero Mathlib imports, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`.

  Formalizes the core integer and polynomial algebraic mechanisms of Theorems 1.1--1.3:
  1. `thm1_quaternionic_cyclic_real_part`:
     For arbitrary integer quaternions `p, q in Z[i,j,k]`, `Re(p * q) = Re(q * p)` and
     `Re((conj a * b) * conj(conj c * d)) = Re(a * conj c * d * conj b)`, proving the
     cyclic trace identity underlying the Quaternionic Modulus-Squared DNN Lifting Theorem (Thm 1.1).
  2. `thm2_raw_quaternionic_hadamard_not_hermitian`:
     Explicit `2 x 2` counterexample showing raw entrywise Hadamard product of quaternionic
     Hermitian PSD matrices fails even to be Hermitian (`i * j = k != -k = conj((-i) * (-j))`).
  3. `thm3_vector_chromatic_elphick_wocjan_equivalence`:
     Exact algebraic equivalence between `s+ <= (s+ + s-) * (1 - 1/t)` and `t >= 1 + s+/s-`
     over integers (cleared denominators), underlying Theorem 1.2(a).
  4. `thm4_kn_rigidity_cauchy_schwarz_shell`:
     Integer algebraic shell for Exact `K_n` Rigidity over `H`: if `s- = n - 1` and
     `s+ + s- = n * (n - 1)`, then `s+ = (n - 1)^2` and `(n - 1) * s- = (n - 1)^2`.
  5. `thm5_weighted_k3_tree_failure_certificate`:
     Exact integer polynomial factorization `t^3 - 201*t - 200 = (t + 1)*(t^2 - t - 200)` and
     strict inequality `s- = (403 - sqrt(801))/2 < 200` (via `801 > 9 = 3^2`, proving `sqrt(801) > 3`),
     certifying Theorem 1.2(c).
  6. `thm6_kn_single_neg_edge_spectrum`:
     Exact integer factorization `t^2 - (n - 4)*t - (3*n - 7)` discriminant `(n - 4)^2 + 4*(3*n - 7) = (n + 6)*(n - 2)`,
     and strict upper bound `(n + 2 - 8/(n+2))^2 > (n + 6)*(n - 2)` cleared by `(n+2)^2` (`+64` remainder!).
  7. `thm7_discrete_real_frustration_gap_polynomials`:
     The three exact polynomial positivity certificates proving that EVERY frustrated real signed
     `K_n^pm` (`n >= 4`) satisfies `min(s+, s-) > (n - 1) + 4*(n - 2)/(n + 2)`:
     - `M_hi^2 - (n - 1)*s0 = 4*(n - 2)^2 / (n + 2)^2 > 0`,
     - `(n*(n - 1) - s0) - (L_hi^2 + (M_hi - L_hi)^2) = 8*(n - 2) / (n + 2)^2 > 0`,
     - Case 2: `2*n*(n - 1)*(n + 2) - (n + 1)*((n + 3)*(n + 2) - 16) = (n - 4)*n^2 + n + 10 > 0`.
  8. `thm8_odd_cycle_and_finite_separation_certificates`:
     Zero-axiom `decide` certificate for `C_3`, `C_5` (`2*sqrt(5) > 4`), `K_4^(1-)` (`6 > 3`),
     `K_5^(1-)` (`(21 - sqrt(33))/2 > 7`), and `K_6^(1-)` (`16 - 4*sqrt(3) > 9`).
-/

namespace MagneticSquareEnergy

/-- Exact integer quaternion `a + b*i + c*j + d*k`. -/
structure ZQuat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def ZQuat.mul (x y : ZQuat) : ZQuat :=
  { a := x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d
    b := x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c
    c := x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b
    d := x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a }

def ZQuat.conj (x : ZQuat) : ZQuat :=
  { a := x.a, b := -x.b, c := -x.c, d := -x.d }

def ZQuat.re (x : ZQuat) : Int := x.a

end MagneticSquareEnergy


