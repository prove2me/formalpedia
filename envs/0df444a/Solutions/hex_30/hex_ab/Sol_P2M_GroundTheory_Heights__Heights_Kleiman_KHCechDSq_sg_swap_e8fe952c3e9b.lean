-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sg_swap_e8fe952c3e9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:13.349484+00:00
-- url     : https://prove2.me/submissions/8ad6f4e5-622c-4e19-b1fc-d15bd2e09136

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_c9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_same_f9972356b433
import Theorems.hex_0e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_ne_ce3525b63774
import Theorems.hex_97.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3
import Theorems.hex_2b.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491
import Theorems.hex_90.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_lt_491f050ac0d5
import Theorems.hex_68.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_gt_b4353da39998
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (I : ∀ k, Finset (ι k)) {p q : Σ k, ι k} (hp : p ∈ Finset.univ.sigma I)
    (hq : q ∈ Finset.univ.sigma I) (hpq : p ≠ q) (hX : ∀ l, (rem (rem I p) q l).Nonempty) :
    sg I p * sg (rem I p) q = -(sg I q * sg (rem I q) p) := by
  obtain ⟨k, i⟩ := p
  obtain ⟨k', i'⟩ := q
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp hq
  simp only [sg]
  rcases lt_trichotomy k k' with hk | rfl | hk
  · have hX' := hX k
    rw [rem_ne _ i' hk.ne, rem_same] at hX'
    have h1 := Finset.card_pos.2 hX'
    rw [Finset.card_erase_of_mem hp] at h1
    rw [faceSign_block_lt I hk i' hp (by omega), faceSign_block_gt I hk i i']
    ring
  · have hii : i ≠ i' := fun h => hpq (by rw [h])
    rcases lt_or_gt_of_ne hii with h | h
    · rw [faceSign_lt I h hp, faceSign_gt I h]
      ring
    · rw [faceSign_lt I h hq, faceSign_gt I h]
      ring
  · have hX' := hX k'
    rw [rem_same, rem_ne _ i hk.ne] at hX'
    have h1 := Finset.card_pos.2 hX'
    rw [Finset.card_erase_of_mem hq] at h1
    rw [faceSign_block_lt I hk i hq (by omega), faceSign_block_gt I hk i' i]
    ring
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
