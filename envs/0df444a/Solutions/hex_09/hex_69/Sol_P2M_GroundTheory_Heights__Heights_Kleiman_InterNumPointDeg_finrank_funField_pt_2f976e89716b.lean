-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_finrank_funField_pt_2f976e89716b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:08.638707+00:00
-- url     : https://prove2.me/submissions/740ffcb0-fef9-4ef2-b651-fbf0d4d1a7a8

import Mathlib
import Definitions.hex_2a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumPointDeg
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_80.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumPoint
import Definitions.hex_9c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPoint
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_04.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDim
import Definitions.hex_56.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumPointDeg
import Theorems.hex_2f.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_aeval_pt_oneBlock_f43e82ddc549
import Theorems.hex_2e.hex_42.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_aeval_pt_eq_zero_iff_63cc2d172641
import Theorems.hex_66.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_InterNumPointDeg_isHomogeneous_oneBlock_0f40a602fefb
import Theorems.hex_9b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_finrank_eq_beef6e4ea699
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c2.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDim_mem_funField_of_mem_chartRing_f686adb35fde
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.InterNumPointDeg
variable {k : Type u} [Field k] {N : ℕ}
variable [Small.{w} k] (pp : Ideal (Poly k N)) [pp.IsPrime]
namespace GroundTheory.Heights₂.Heights.Kleiman.InterNumPointDeg
theorem _root_.solution (hrel : ∃ i, (X i : Poly k N) ∉ pp) :
    Module.finrank k (funField (k := k) (pt.{u, w} pp)) =
      FieldNumbers.resDeg (pp.comap (oneBlock (S := k) (N := N)).toRingHom) := by
  set P := pp.comap (oneBlock (S := k) (N := N)).toRingHom
  have hΦ : ∀ f : OneRing k N, (Shrink.algEquiv k (coneField P)).symm
      (algebraMap (OneRing k N ⧸ P) (coneField P) (Ideal.Quotient.mk P f)) =
        aeval (pt.{u, w} pp) (oneBlock (S := k) (N := N) f) := fun f => by
    rw [aeval_pt_oneBlock]; rfl
  obtain ⟨i, hi⟩ := hrel
  have hyi : pt.{u, w} pp i ≠ 0 := by
    rw [← aeval_X (R := k) (pt.{u, w} pp) i, Ne, aeval_pt_eq_zero_iff]; exact hi
  have hmap : (FieldNumbers.homFracDegZero P).map (Shrink.algEquiv k (coneField P)).symm.toAlgHom =
      funField (k := k) (pt.{u, w} pp) := by
    rw [FieldNumbers.homFracDegZero, IntermediateField.adjoin_map]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨_, ⟨b, f, g, hf, hg, hgP, rfl⟩, rfl⟩
      have hF := isHomogeneous_oneBlock hf
      have hG := isHomogeneous_oneBlock hg
      have hchart : ∀ (F : Poly k N), F.IsHomogeneous (b ()) →
          aeval (pt.{u, w} pp) F / pt.{u, w} pp i ^ b () ∈ funField (k := k) (pt.{u, w} pp) := fun F hF' =>
        VeryAmpleDim.mem_funField_of_mem_chartRing hyi ⟨F, X i ^ b (), b (), pow_mem (X_mem_monos
          (Finset.mem_singleton_self i)) _, hF', isHomogeneous_X_pow _ _, by rw [map_pow, aeval_X]⟩
      convert IntermediateField.div_mem _ (hchart _ hF) (hchart _ hG) using 1
      rw [div_div_div_cancel_right₀ (pow_ne_zero (b ()) hyi), ← hΦ, ← hΦ, map_div₀]
      rfl
    · rintro _ ⟨j, l, hj, rfl⟩
      apply IntermediateField.subset_adjoin
      have hjP : (X (⟨(), j⟩ : Σ _ : Unit, Fin (N + 1)) : OneRing k N) ∉ P := by
        change oneBlock (S := k) (N := N) (X (⟨(), j⟩ : Σ _ : Unit, Fin (N + 1))) ∉ pp
        rw [← aeval_pt_eq_zero_iff, aeval_pt_oneBlock]; exact hj
      refine ⟨_, ⟨NumbersDVR.blockWeight (fun _ : Unit => Fin (N + 1)) ⟨(), l⟩, X ⟨(), l⟩, X ⟨(), j⟩,
        isWeightedHomogeneous_X k _ _,
        isWeightedHomogeneous_X k _ _, hjP, rfl⟩, ?_⟩
      simp only [AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, map_div₀, hΦ, aeval_pt_oneBlock]
      rfl
  unfold FieldNumbers.resDeg
  rw [dif_pos (inferInstance : P.IsPrime), ← hmap]
  exact ((FieldNumbers.homFracDegZero P).equivMap _).toLinearEquiv.finrank_eq.symm
end GroundTheory.Heights₂.Heights.Kleiman.InterNumPointDeg
