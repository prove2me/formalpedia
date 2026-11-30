-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.total_contraction_sq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:36.315922+00:00
-- url     : https://prove2.me/submissions/4e92a223-5c2c-4376-a139-ced2441a7674

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_LemmaBAlt_antisymmetric_double_sum_eq_zero
import Theorems.hex_7a.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_exterior_contraction_sq_zero
import Theorems.hex_3e.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_contraction_anticommute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (u : Fin n → P) : totalContraction u * totalContraction u = 0 := by
  unfold totalContraction
  rw [Finset.sum_mul_sum]
  refine antisymmetric_double_sum_eq_zero _ (fun a => ?_) (fun a b => ?_)
  · rw [smul_mul_smul_comm, exterior_contraction_sq_zero, smul_zero]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, contraction_anticommute a b, smul_neg, mul_comm (u a)]
end Formalism.MainNotions.LemmaBAlt
