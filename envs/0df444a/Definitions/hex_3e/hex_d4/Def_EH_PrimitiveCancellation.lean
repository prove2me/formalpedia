-- Prove2me | Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation
-- name    : EH_PrimitiveCancellation
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:24.612294+00:00
-- url     : https://prove2.me/theorems/3ed42ad0-1536-5925-b0a9-cab08b257c1d
-- title:
--   Definitions from PrimitiveCancellation: EPrimitive, PrimitiveCancellation, primitiveWave
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `EPrimitive`, `PrimitiveCancellation`, `primitiveWave`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- The nonprincipal Fourier sum with each twisted ψ evaluated at its conductor.
The phase is still evaluated modulo q. -/
noncomputable def primitiveWave (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- Maximum over reduced residues, with the norm outside the character sum.
Set the unused q = 0 term to zero. -/
noncomputable def EPrimitive (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖primitiveWave x a‖ / (q.totient : ℝ)

/-- The cancellation required at a fixed level. -/
def PrimitiveCancellation (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam


