-- Prove2me | Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR
-- name    : GWWPhaseCerts_8CMRGR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T01:44:28.411701+00:00
-- url     : https://prove2.me/theorems/f481f158-6184-5b2e-8e21-08d63ecb1fb8
-- title:
--   Core Lean 4 Definitions for Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-As
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wadia Third-Order Phase Transition in 2D Lattice Yang-Mills Theory** (`ARR-2026-5NV93DX2G88CMRGR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GWWPhaseCerts.lean` ([AIRR.SCIENCE record `ARR-2026-5NV93DX2G88CMRGR`](https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean (definitions)

/-!
Standalone Zero-Import Lean 4.36.0 Proof Kernel for Paper YM-7:
  Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector
  SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the
  Gross-Witten-Wadia Third-Order Phase Transition in 2D Lattice Yang-Mills Theory.

Compiles with: lean -DwarningAsError=true src/lean/GWWPhaseCerts.lean
Dependencies: ZERO imports, ZERO sorry, ZERO Classical.choice.
-/

namespace YMGWWPhase

/-! ## Section 1: Exact Algebraic & Combinatorial Lemmas -/

/-- Constructive factorial product bound m! * r! <= (m + r)! (powers I_m(s) <= ((s/2)^m / m!) I_0(s)). -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact finite-N Borodin-Okounkov index multiplicity sum: 2 * sum_{j=1}^L j = L * (L + 1). -/
def triSum : Nat -> Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

/-! ## Section 2: Exact Integer Verification of All 26 GWW Phase Certificates -/

-- Scaled by 10^8 for strong-coupling Borodin-Okounkov gap enclosures:
def boCertValid (boLo exLo exHi boHi sigLo : Nat) : Bool :=
  (boLo > 0) && (boLo <= exLo) && (exLo <= exHi) && (exHi <= boHi) && (sigLo > 0)

-- Scaled by 10^6 for winding-sector SU(N) vs U(N) splitting:
def windCertValid (fULo fUHi fSuLo fSuHi dfLo dfHi dsigLo dsigHi : Nat) : Bool :=
  (fULo <= fUHi) && (fSuLo <= fSuHi) && (dfLo > 0) && (dfLo <= dfHi) &&
  (fSuLo >= fULo + dfLo) && (fSuHi <= fUHi + dfHi) && (dsigLo > 0) && (dsigLo <= dsigHi)

-- Scaled by 10^6 for weak-coupling & critical Toeplitz vs GWW/Mehta bounds:
def weakCertValid (fULo fUHi fInfLo fMehtaHi sigULo sigInfLo : Nat) : Bool :=
  (fULo > 0) && (fULo <= fUHi) && (fUHi <= fInfLo) && (fUHi <= fMehtaHi) &&
  (sigULo >= sigInfLo) && (sigInfLo > 0)

/-! ## Section 3: Axiom Audit (0 sorry, 0 Classical.choice) -/

end YMGWWPhase


