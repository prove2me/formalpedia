-- Prove2me | Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli
-- name    : EH_ExceptionalModuli
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:27.158766+00:00
-- url     : https://prove2.me/theorems/f369d7ae-68c2-5d3a-85be-aaf631e53aa4
-- title:
--   Definitions from ExceptionalModuli: ExceptionalWeightBound, PrimeWindowBound, exceptionalModuli, exceptionalWeight, primeWindow
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `ExceptionalWeightBound`, `PrimeWindowBound`, `exceptionalModuli`, `exceptionalWeight`, `primeWindow`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ExceptionalModuli.lean

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset
open scoped Classical

namespace ElliottHalberstam

noncomputable def primeWindow (σ θ : ℝ) (x : ℕ) : Finset ℕ :=
  Ioc ⌊(x : ℝ) ^ σ⌋₊ ⌊(x : ℝ) ^ θ⌋₊

/-- Only use moduli above a level where Bombieri–Vinogradov is available. -/
def PrimeWindowBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ primeWindow σ θ x, E x q ≤ C * x / Real.log x ^ A

/-- An exceptional modulus has at least one large discrepancy in the sense
of the maximum E. The inequality is strict. -/
noncomputable def exceptionalModuli (σ θ A : ℝ) (x : ℕ) : Finset ℕ :=
  (primeWindow σ θ x).filter fun q ↦
    (x : ℝ) / Real.log x ^ (A + 2) < (q.totient : ℝ) * E x q

noncomputable def exceptionalWeight (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, (q.totient : ℝ)⁻¹

/-- A necessary and sufficient concentration condition, measured across moduli. -/
def ExceptionalWeightBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    exceptionalWeight σ θ A x ≤ C / Real.log x ^ A

end ElliottHalberstam


