-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.highest_weight_datum_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:06.447182+00:00
-- url     : https://prove2.me/submissions/641f35bd-3081-48ad-b8cf-a376922f0628

import Definitions.hex_5e.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_DoubleSumDiagSplit
import Definitions.hex_65.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall
import Theorems.hex_37.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_one_le_highestWeightBoundConst
import Theorems.hex_e5.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_le_mul_of_sq_le_mul_sq
import Theorems.hex_66.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_noncompact_lowering_norm_small
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a6.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_b2Id
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {w : M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution {d Λ₀ : Fin n → ℝ} {t : ℝ} (ht : 1 ≤ t) (hw : IsHWDatum ε E lam w)
    (hΛ : lowK ε lam = t • d + Λ₀) :
    (∀ a b, InNP ε d a b → ‖E a b w‖ ≤ highestWeightBoundConst ε d Λ₀) ∧
      (∀ a b, InLL ε d a b →
        ‖E a b w - (if a = b then (((t * d a : ℝ)) : ℂ) else 0) • w‖ ≤ highestWeightBoundConst ε d Λ₀) ∧
      ∀ X : Matrix (Fin n) (Fin n) ℂ,
        ‖actM E X w - ((t : ℂ) * trace (dMat d * X)) • w‖ ≤
          highestWeightBoundConst ε d Λ₀ * Real.sqrt t * l1 X := by
  have hb := b2Id
  unfold RaisingLoweringNormIdentities at hb
  obtain ⟨hI1, hI2, -⟩ := hb n ε M E lam w hw
  have hw1 : ‖w‖ = 1 := hw.2.2.1
  have hdiag : ∀ a, E a a w = ((lowK ε lam a : ℝ) : ℂ) • w := hw.2.2.2.1.1
  have hup : ∀ a b, a < b → ε a = ε b → E a b w = 0 := hw.2.2.2.1.2
  set C := highestWeightBoundConst ε d Λ₀ with hCdef
  set K0 := nsq (rho n) - nsq (rhoN ε - rhoC ε) with hK0
  set S := ∑ a, |d a| with hS
  set T := ∑ a, |Λ₀ a| with hT
  have hC1 : 1 ≤ C := one_le_highestWeightBoundConst ε d Λ₀
  have hCe : C = |K0| + 2 * S + 2 * T + 1 := rfl
  have hS0 : 0 ≤ S := sum_nonneg fun a _ => abs_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun a _ => abs_nonneg _
  have hK0a := abs_nonneg K0
  have hdS : ∀ a, |d a| ≤ S := fun a =>
    single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hΛT : ∀ a, |Λ₀ a| ≤ T := fun a =>
    single_le_sum (f := fun a => |Λ₀ a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hL : ∀ a, lowK ε lam a = t * d a + Λ₀ a := by
    intro a; rw [hΛ]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht0 : 0 ≤ t := by linarith
  have hdiff : ∀ a b, lowK ε lam a - lowK ε lam b ≤ (2 * S + 2 * T) * t := by
    intro a b
    rw [hL, hL]
    have e1 : t * d a ≤ t * |d a| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
    have e2 : -(t * d b) ≤ t * |d b| := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (d b)) ht0; linarith
    have e3 := le_abs_self (Λ₀ a)
    have e4 := neg_abs_le (Λ₀ b)
    have e5 : t * |d a| ≤ t * S := mul_le_mul_of_nonneg_left (hdS a) ht0
    have e6 : t * |d b| ≤ t * S := mul_le_mul_of_nonneg_left (hdS b) ht0
    have e7 := hΛT a
    have e8 := hΛT b
    have e9 : T ≤ T * t := by nlinarith
    nlinarith
  have hsqb : ∀ a b, a ≠ b → ‖E a b w‖ ^ 2 ≤ C * t := by
    intro a b hab
    have hKt : |K0| ≤ |K0| * t := by nlinarith
    rcases lt_or_gt_of_ne hab with h | h <;> by_cases he : ε a = ε b
    · rw [hup a b h he]; simp; positivity
    · have h1 := hI2 a b h he
      have h2 := noncompact_lowering_norm_small hw h he
      have h3 := hdiff a b
      rw [h1]; nlinarith
    · have h1 := hI1 b a h he.symm
      have h3 := hdiff b a
      rw [h1]; nlinarith
    · have h2 := noncompact_lowering_norm_small hw h (Ne.symm he)
      nlinarith
  have hsq1 : 1 ≤ Real.sqrt t := by
    rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ht
  have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have hdg : ∀ a, ‖E a a w - (((t * d a : ℝ)) : ℂ) • w‖ = |Λ₀ a| := by
    intro a
    rw [hdiag a, ← sub_smul, ← Complex.ofReal_sub, norm_smul, hw1, mul_one, hL a]
    rw [show t * d a + Λ₀ a - t * d a = Λ₀ a by ring, Complex.norm_real, Real.norm_eq_abs]
  have hentry : ∀ a b,
      ‖E a b w - (if a = b then (((t * d a : ℝ)) : ℂ) else 0) • w‖ ≤ C * Real.sqrt t := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hdg]
      have := hΛT a
      nlinarith
    · rw [if_neg hab, zero_smul, sub_zero]
      exact le_mul_of_sq_le_mul_sq (norm_nonneg _) hC1 hsq1 (by rw [hsq2]; exact hsqb a b hab)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨h, he, -⟩ | ⟨h, he⟩
    · rw [hup a b h he, norm_zero]; linarith
    · have h2 := noncompact_lowering_norm_small hw h (Ne.symm he)
      have := le_mul_of_sq_le_mul_sq (norm_nonneg (E a b w)) hC1 le_rfl (by nlinarith)
      linarith
  · intro a b hab
    obtain ⟨he, hd⟩ := hab
    by_cases h0 : a = b
    · subst h0
      rw [if_pos rfl, hdg]
      have := hΛT a
      linarith
    · rw [if_neg h0, zero_smul, sub_zero]
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [hup a b h he, norm_zero]; linarith
      · have h1 := hI1 b a h he.symm
        rw [hL, hL, hd] at h1
        have e7 := hΛT a
        have e8 := hΛT b
        have e3 := neg_abs_le (Λ₀ a)
        have e4 := le_abs_self (Λ₀ b)
        have := le_mul_of_sq_le_mul_sq (norm_nonneg (E a b w)) hC1 le_rfl (by rw [h1]; nlinarith)
        linarith
  · intro X
    have key : actM E X w - ((t : ℂ) * trace (dMat d * X)) • w =
        ∑ a, ∑ b, X a b • (E a b w - (if a = b then (((t * d a : ℝ)) : ℂ) else 0) • w) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp [actM, LinearMap.sum_apply]
      · simp only [Matrix.trace, dMat, Matrix.diag, Matrix.diagonal_mul, ite_smul, zero_smul,
          smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul,
          Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        push_cast
        ring
    rw [key]
    calc ‖∑ a, ∑ b, X a b • (E a b w - (if a = b then (((t * d a : ℝ)) : ℂ) else 0) • w)‖
        ≤ ∑ a, ∑ b, ‖X a b‖ * (C * Real.sqrt t) :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
            (sum_le_sum fun b _ => by
              rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hentry a b) (norm_nonneg _)))
      _ = C * Real.sqrt t * l1 X := by
          unfold l1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
