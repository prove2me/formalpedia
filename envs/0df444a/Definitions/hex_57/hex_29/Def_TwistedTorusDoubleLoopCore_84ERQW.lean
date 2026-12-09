-- Prove2me | Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW
-- name    : TwistedTorusDoubleLoopCore_84ERQW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:35:26.610877+00:00
-- url     : https://prove2.me/theorems/57294b78-3535-5bc4-8568-e64f5768633b
-- title:
--   Core Lean 4 Definitions for Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twis
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)** (`ARR-2026-5FZEKVPNNE84ERQW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TwistedTorusDoubleLoopCore.lean` ([AIRR.SCIENCE record `ARR-2026-5FZEKVPNNE84ERQW`](https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean (definitions)

/-
  TwistedTorusDoubleLoopCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F90
  (ARR-2026-5FZEKVPNNE84ERQW):
  "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting
   Invariance, and Complete Smith Normal Form of Twisted Torus Double-Loop
   Circulants T(q, m) = Cay(Z_{qm}, {+-1, +-m})".

  Strictly constructive:
    * Zero Mathlib imports, zero Classical.choice, zero sorryAx, zero ofReduceBool.
    * Compiles cleanly with `-DwarningAsError=true`.

  Verified exact infinite algebraic cores:
    1. Exact Perron eigenvalue identity and unconditional coprimality
       gcd(q^2 + q*m - 1, q^2 * lambda_0(q, m)) = 1 for ALL odd q = 2p+1, odd m = 2r+1
       (driving the 3-column inverse denominator s_N = q^2 * lambda_0(q, m)).
    2. Exact odd-even 2-adic obstruction proving NO odd mode j ever vanishes
       in T(2p+1, 2r): v_2(j*(m-2)) != v_2((2k+1)*q*m) for all odd j, odd q, even m.
    3. Exact oddness of both the reduced Perron eigenvalue
       tilde_lambda_0(p, 2r) = (2r^2 + 2r - 1) + 2r(p - 1) and the half
       Pell-Lucas numbers H_r for all p, r in Nat.
    4. Zero-axiom finite integer certificates for T(3,15), T(9,9), T(3,51),
       T(9,8), and T(6,6) nullity/SNF witnesses.
-/

namespace TwistedTorusDoubleLoopCore

/-- Odd-odd Perron eigenvalue lambda_0(2p+1, 2r+1) = ((2p+1)+(2r+1))*((2p+1)*(2r+1)-1)/4
    written directly as an exact Nat polynomial: (p + r + 1) * (2*p*r + p + r). -/
def lam0OddOdd (p r : Nat) : Nat :=
  (p + r + 1) * (2 * p * r + p + r)

/-- Half Pell-Lucas numbers H_r (H_0 = 1, H_1 = 1, H_{r+2} = 2 H_{r+1} + H_r). -/
def pellLucas : Nat → Int
  | 0 => 1
  | 1 => 1
  | r + 2 => 2 * pellLucas (r + 1) + pellLucas r

end TwistedTorusDoubleLoopCore


