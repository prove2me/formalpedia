-- Prove2me | solution 2 for GlobalTheory.GraphLocal.mem_placeAlg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:06.910525+00:00
-- url     : https://prove2.me/submissions/6e242328-0779-4b8d-8a01-c594f9021612

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.GraphLocal
open GlobalTheory.FieldPair
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
theorem solution {E : Place (algebraMap ℂ K)} {e : K} : e ∈ placeAlg E ↔ e ∈ E.ring := by 
  exact Iff.rfl
