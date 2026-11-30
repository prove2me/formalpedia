-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:33.209713+00:00
-- url     : https://prove2.me/submissions/82678934-655a-41e4-a7fe-f4a9e11c2d9f

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_6f.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_res_eq_of_cechD_51c1bf112f18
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {S : Type} [CommRing S]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (I : KH.Cell K ι 1) (k₀ : K)
    {a b : ι k₀} (hab : a ≠ b) (hI : I.1 k₀ = {a, b}) (hother : ∀ l, l ≠ k₀ → (I.1 l).card = 1)
    (J₁ J₂ : KH.Cell K ι 0) (h₁ : J₁.1 = Function.update I.1 k₀ ((I.1 k₀).erase a))
    (h₂ : J₂.1 = Function.update I.1 k₀ ((I.1 k₀).erase b)) {f : KH.CechC S ι M 0}
    (h0 : KH.cechD S ι M 0 f = 0) :
    KH.cellRes S M J₁.1 I.1 (f J₁) = KH.cellRes S M J₂.1 I.1 (f J₂) := by
  classical
  have hne : ∀ k, (I.1 k).Nonempty := I.2.1
  have hcard₀ : (I.1 k₀).card = 2 := by rw [hI]; exact Finset.card_pair hab
  have hface : ∀ i ∈ I.1 k₀, (∀ l, (Function.update I.1 k₀ ((I.1 k₀).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I.1 k₀ ((I.1 k₀).erase i) l).card - 1) = 0 := by
    intro i hi
    have hc : ((I.1 k₀).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hcard₀]
    refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self]; exact Finset.card_pos.mp (by omega)
      · rw [Function.update_of_ne hl]; exact hne l
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self, hc]; rfl
      · rw [Function.update_of_ne hl, hother l hl]; rfl
  have ha : a ∈ I.1 k₀ := by rw [hI]; simp
  have hb : b ∈ I.1 k₀ := by rw [hI]; simp
  obtain rfl : J₁ = ⟨_, hface a ha⟩ := Subtype.ext h₁
  obtain rfl : J₂ = ⟨_, hface b hb⟩ := Subtype.ext h₂
  have hsign : KH.faceSign I.1 k₀ b = -KH.faceSign I.1 k₀ a := by
    unfold KH.faceSign
    rcases lt_or_gt_of_ne hab with h | h
    · have e₁ : ((I.1 k₀).filter (· < a)).card = 0 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      have e₂ : ((I.1 k₀).filter (· < b)).card = 1 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
    · have e₁ : ((I.1 k₀).filter (· < a)).card = 1 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      have e₂ : ((I.1 k₀).filter (· < b)).card = 0 := by
        rw [hI]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      rw [e₁, e₂, add_comm 1, pow_succ, zero_add]; ring
  have hs : KH.faceSign I.1 k₀ a = 1 ∨ KH.faceSign I.1 k₀ a = -1 := by
    unfold KH.faceSign; exact neg_one_pow_eq_or ℤ _
  have hd : KH.cechD S ι M 0 f I = KH.faceSign I.1 k₀ a •
      (KH.cellRes S M _ I.1 (f ⟨_, hface a ha⟩) - KH.cellRes S M _ I.1 (f ⟨_, hface b hb⟩)) := by
    change (∑ k : K, ∑ i ∈ I.1 k, _ :
      KH.CechC S ι M 0 →ₗ[MRingOver S ι] LocalizedModule (KH.cellMon S I.1) M) f = _
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_add_of_mem a b ha hb hab, dif_pos (hface a ha),
      dif_pos (hface b hb)]
    · rw [hsign, LinearMap.add_apply]
      change KH.faceSign I.1 k₀ a • (KH.cellRes S M _ I.1 (f _)) +
        (-KH.faceSign I.1 k₀ a) • (KH.cellRes S M _ I.1 (f _)) = _
      rw [neg_smul, ← sub_eq_add_neg]
      exact (zsmul_sub _ _ _).symm
    · intro i hi hne'
      have : i = a ∨ i = b := by rw [hI] at hi; simpa using hi
      tauto
    · intro l _ hl
      refine Finset.sum_eq_zero fun i hi => dif_neg fun h => ?_
      have := (h.1 l)
      rw [Function.update_self, ← Finset.card_pos, Finset.card_erase_of_mem hi, hother l hl] at this
      omega
    · intro h; exact absurd (Finset.mem_univ k₀) h
  exact GenTwistGenerated.res_eq_of_cechD hs hd h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
