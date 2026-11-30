-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_X_mul_1d7d9425b04c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:56.453365+00:00
-- url     : https://prove2.me/submissions/2e4dd7ee-a28e-43b8-ba2b-0dde34451f15

import Mathlib
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_62.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMixedDiffLinear
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
import Theorems.hex_f1.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
import Theorems.hex_07.hex_db.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classList_single_add_perm_ed287dfb2f19
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_9d.hex_30.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_monomial_eq_0ee7393f4501
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {σ : Type*} [DecidableEq σ] (cls : σ → K → ℤ) (s : σ) (H : MvPolynomial σ ℤ)
    (Q : List (K → ℤ)) (W : Ideal (MRing ι O)) :
    classNum cls (X s * H) Q W =
      ∑ μ ∈ H.support, H.coeff μ * vNumL W (cls s :: (classList cls μ ++ Q)) := by
  conv_lhs => rw [H.as_sum, Finset.mul_sum]
  have h := map_sum (classNumAddHom cls Q W) (fun μ => X s * monomial μ (H.coeff μ)) H.support
  simp only [classNumAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  rw [h]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show (X s : MvPolynomial σ ℤ) = monomial (Finsupp.single s 1) 1 from rfl, monomial_mul,
    one_mul, classNum_monomial_eq]
  congr 1
  exact vNumL_perm W ((classList_single_add_perm cls s μ).append_right Q)
end GroundTheory.Heights₂.Heights.NumbersDVR
