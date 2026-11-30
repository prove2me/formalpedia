-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.sesq_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:54.795102+00:00
-- url     : https://prove2.me/submissions/0b362dd0-7b61-420f-9f0a-9edfc02c5339

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_98.hex_00.Thm_GlobalTheory_MixedDiscriminant_eq_sum_single
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution {F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hF : IsSesq F) (v w : Fin n → ℂ) :
    F v w = ∑ a, conj (w a) * F v (Pi.single a 1) := by
  let L : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun x => F v x
      map_add' := fun x y => hF.add_right v x y
      map_smul' := fun c x => hF.smul_right c v x }
  change L w = ∑ a, conj (w a) * L (Pi.single a 1)
  conv_lhs => rw [eq_sum_single w, map_sum]
  simp [map_smulₛₗ]
end GlobalTheory.MixedDiscriminant
