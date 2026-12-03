-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_koszul_homogeneous_3d5b5d9ab1aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:51:59.16048+00:00
-- url     : https://prove2.me/submissions/8ae0da5e-beb1-4a9c-9e93-a5e67cc8a8ba

import Mathlib
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_62.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMixedDiffLinear
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
import Theorems.hex_30.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_pairDiff_7f3a95024044
import Theorems.hex_44.hex_df.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_koszul_finset_1a72aab2fcc7
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ab.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_homogeneousComponent_linear_mul_3e7d2fbc49db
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
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {m : ℕ} (G : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ)
    (hG : ∀ i, (G i).IsHomogeneous (m - 1)) (hrel : ∑ i, pairDiff i * G i = 0) :
    ∃ K : Fin n → Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ,
      (∀ i j, K i j = -K j i) ∧ (∀ i j, (K i j).IsHomogeneous (m - 2)) ∧
      (m - 1 = 0 → ∀ i j, K i j = 0) ∧ ∀ i, G i = ∑ j, pairDiff j * K i j := by
  obtain ⟨K, hK, hGK⟩ := koszul_finset Finset.univ G
    (fun i h => absurd (Finset.mem_univ i) h) hrel
  refine ⟨fun i j => if m - 1 = 0 then 0 else homogeneousComponent (m - 2) (K i j),
    fun i j => ?_, fun i j => ?_, fun hm i j => if_pos hm, fun i => ?_⟩
  · split_ifs
    · simp
    · show homogeneousComponent (m - 2) (K i j) = -homogeneousComponent (m - 2) (K j i)
      rw [hK i j, map_neg]
  · split_ifs
    · exact isHomogeneous_zero _ _ _
    · exact homogeneousComponent_isHomogeneous _ _
  · have h := congrArg (homogeneousComponent (m - 1)) (hGK i)
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hG i)), if_pos rfl,
      map_sum] at h
    simp only [homogeneousComponent_linear_mul (isHomogeneous_pairDiff _)] at h
    rw [h]
    by_cases hm : m - 1 = 0
    · simp [hm]
    · simp only [hm, if_false]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m - 1 - 1 = m - 2 by omega]
end GroundTheory.Heights₂.Heights.NumbersDVR
