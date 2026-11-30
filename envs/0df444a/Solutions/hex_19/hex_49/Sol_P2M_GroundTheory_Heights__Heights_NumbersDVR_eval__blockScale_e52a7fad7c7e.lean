-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:56.007929+00:00
-- url     : https://prove2.me/submissions/e87d6a62-9573-41c5-9558-13535ca5dea6

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
import Theorems.hex_fa.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (f : R →+* T) (t : K → T) (a : (Σ k, ι k) → T) {F : MRing ι R} {b : K → ℕ}
    (hF : IsMultiHomog F b) :
    eval₂ f (fun s => t s.1 * a s) F = (∏ k, t k ^ b k) * eval₂ f a F := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight (blockWeight ι) d = b := hF (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [← hw, prod_pow_blockWeight]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR
