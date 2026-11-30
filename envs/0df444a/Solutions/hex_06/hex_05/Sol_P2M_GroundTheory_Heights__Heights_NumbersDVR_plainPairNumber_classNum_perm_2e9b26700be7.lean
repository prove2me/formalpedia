-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:08.758215+00:00
-- url     : https://prove2.me/submissions/5e7c7385-b152-4b2b-a98d-97d64c931aae

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Theorems.hex_81.hex_09.Thm_P2M_GroundTheory_Heights__Heights_FlagTypings_vNumL_perm_1d903d9128b0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
theorem _root_.solution {σ : Type*} (cls : σ → K → ℤ) (H : MvPolynomial σ ℤ) {L₁ L₂ : List (K → ℤ)}
    (h : L₁.Perm L₂) (W : Ideal (MRing ι O)) : classNum cls H L₁ W = classNum cls H L₂ W := by
  unfold classNum
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [FlagTypings.vNumL_perm W (h.append_left _)]
end GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
