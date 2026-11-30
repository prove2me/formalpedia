-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.cf_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:44:44.259527+00:00
-- url     : https://prove2.me/submissions/cd1b0632-8985-40cc-9a23-ab4d281e5eaa

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_apply
import Theorems.hex_41.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_int
import Theorems.hex_91.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_intH
import Theorems.hex_e4.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ae_mem_gv
import Theorems.hex_b1.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_continuous
import Theorems.hex_88.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_inv_le
import Theorems.hex_32.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_mul_le
import Theorems.hex_84.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_nonneg
import Theorems.hex_a1.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_inv_mem
import Theorems.hex_b2.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_mul
import Theorems.hex_eb.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_adj
import Theorems.hex_66.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_mul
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
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution (hGL : GNLower) (ha : 0 ≤ X.a) {T T' : Set (Mt k r)} (hT : IsCompact T)
    (hT' : IsCompact T') :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ Ψ Ψ' : Mat k r → ℂ, Continuous Ψ → Continuous Ψ' →
      tsupport Ψ ⊆ T → tsupport Ψ' ⊆ T' → ∀ M M' : ℝ, (∀ x, ‖Ψ x‖ ≤ M) → (∀ x, ‖Ψ' x‖ ≤ M') →
      ∀ g ∈ GV k r, ‖cf D X Ψ Ψ' g‖ ≤ κ * M * M' * gN g ^ (-X.a) := by
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (gN_continuous (k := k) (r := r)).continuousOn
  obtain ⟨B', hB'⟩ := hT'.exists_bound_of_continuousOn (gN_continuous (k := k) (r := r)).continuousOn
  have hB1 : (1 : ℝ) ≤ max B 1 := le_max_right _ _
  have hB1' : (1 : ℝ) ≤ max B' 1 := le_max_right _ _
  have hH : (1 : ℝ) ≤ gN (Hpk k r) ^ 2 + 1 := by nlinarith [sq_nonneg (gN (Hpk k r))]
  set c : ℝ := max B' 1 * ((gN (Hpk k r)) ^ 2 + 1) * max B 1 with hc
  have hc1 : 1 ≤ c := by
    have := mul_le_mul (mul_le_mul hB1' hH zero_le_one (by linarith)) hB1 zero_le_one (by positivity)
    simpa [hc] using this
  set Cw' : ℝ := max X.Cw 0 with hCw'
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hTm' : MeasurableSet T' := hT'.isClosed.measurableSet
  refine ⟨Cw' * c ^ X.a * D.μG.real T * D.μG.real T', by positivity, ?_⟩
  intro Ψ Ψ' hΨ hΨ' hsT hsT' M M' hM hM' g hg
  have hsΨ : HasCompactSupport Ψ := IsCompact.of_isClosed_subset hT (isClosed_tsupport _) hsT
  have hsΨ' : HasCompactSupport Ψ' := IsCompact.of_isClosed_subset hT' (isClosed_tsupport _) hsT'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hgpos : 0 < gN g := lt_of_lt_of_le one_pos (hGL k r g hg)
  have hz : ∀ x y : Mt k r, (Matrix.of x : Mat k r) ∈ GV k r → x ∈ T → (Matrix.of y : Mat k r) ∈ GV k r →
      y ∈ T' → gN ((Matrix.of y)⁻¹ * g * Matrix.of x) ^ (-X.a) ≤ c ^ X.a * gN g ^ (-X.a) := by
    intro x y hx hxT hy hyT
    have hzG : (Matrix.of y)⁻¹ * g * Matrix.of x ∈ GV k r := gv_mul (gv_mul (gv_inv_mem hy) hg) hx
    have hz1 : 1 ≤ gN ((Matrix.of y)⁻¹ * g * Matrix.of x) := hGL k r _ hzG
    have hxB : gN (Matrix.of x) ≤ max B 1 := by
      have h1 : ‖gN (Matrix.of x : Mat k r)‖ ≤ B := hB x hxT
      rw [Real.norm_of_nonneg (gN_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    have hyB : gN (Matrix.of y) ≤ max B' 1 := by
      have h1 : ‖gN (Matrix.of y : Mat k r)‖ ≤ B' := hB' y hyT
      rw [Real.norm_of_nonneg (gN_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    have hxi : gN (Matrix.of x)⁻¹ ≤ (gN (Hpk k r) ^ 2 + 1) * max B 1 :=
      (gN_inv_le hx).trans (mul_le_mul (by linarith) hxB (gN_nonneg _) (by linarith))
    have e : g = Matrix.of y * ((Matrix.of y)⁻¹ * g * Matrix.of x) * (Matrix.of x)⁻¹ := by
      calc g = (Matrix.of y * (Matrix.of y)⁻¹) * g * (Matrix.of x * (Matrix.of x)⁻¹) := by
            rw [gv_mul_inv hy, gv_mul_inv hx, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hge : gN g ≤ c * gN ((Matrix.of y)⁻¹ * g * Matrix.of x) := by
      calc gN g = gN (Matrix.of y * ((Matrix.of y)⁻¹ * g * Matrix.of x) * (Matrix.of x)⁻¹) := by rw [← e]
        _ ≤ gN (Matrix.of y * ((Matrix.of y)⁻¹ * g * Matrix.of x)) * gN (Matrix.of x)⁻¹ := gN_mul_le _ _
        _ ≤ gN (Matrix.of y) * gN ((Matrix.of y)⁻¹ * g * Matrix.of x) * gN (Matrix.of x)⁻¹ :=
            mul_le_mul_of_nonneg_right (gN_mul_le _ _) (gN_nonneg _)
        _ ≤ max B' 1 * gN ((Matrix.of y)⁻¹ * g * Matrix.of x) * ((gN (Hpk k r) ^ 2 + 1) * max B 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hyB (gN_nonneg _)) hxi (gN_nonneg _)
              (mul_nonneg (by linarith) (gN_nonneg _))
        _ = c * gN ((Matrix.of y)⁻¹ * g * Matrix.of x) := by rw [hc]; ring
    have hdiv : gN g / c ≤ gN ((Matrix.of y)⁻¹ * g * Matrix.of x) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc gN ((Matrix.of y)⁻¹ * g * Matrix.of x) ^ (-X.a) ≤ (gN g / c) ^ (-X.a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hgpos (by linarith)) hdiv (by linarith)
      _ = c ^ X.a * gN g ^ (-X.a) := by
          rw [Real.div_rpow hgpos.le (by linarith), Real.rpow_neg (by linarith : (0 : ℝ) ≤ c),
            div_inv_eq_mul, mul_comm]
  set Q : ℝ := D.μG.real T * (M * (Cw' * (c ^ X.a * gN g ^ (-X.a)))) with hQ
  have hinner : ∀ y : Mt k r, (Matrix.of y : Mat k r) ∈ GV k r → y ∈ T' →
      ‖⟪X.σ g (V D X Ψ), X.σ (Matrix.of y) X.w⟫_ℂ‖ ≤ Q := by
    intro y hy hyT
    have hyg : (Matrix.of y)⁻¹ * g ∈ GV k r := gv_mul (gv_inv_mem hy) hg
    rw [sig_adj hy, ← sig_mul (gv_inv_mem hy) hg, V_apply hΨ hsΨ hyg, norm_inner_symm,
      ← integral_inner (V_intH hΨ hsΨ hyg) X.w, hQ, ← smul_eq_mul (D.μG.real T),
      ← integral_indicator_const _ hTm]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hTm).2
      (integrableOn_const (D.haarG.finite_compact _ hT).ne enorm_ne_top)) ?_
    filter_upwards [ae_mem_gv D.haarG.conc] with x hx
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT, inner_smul_right, norm_mul]
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
      refine (X.dec _ (gv_mul hyg hx)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (gN_nonneg _) _)).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)))
      exact hz x y hx hxT hy hyT
    · rw [Set.indicator_of_notMem hxT,
        show Ψ (Matrix.of x) = 0 from image_eq_zero_of_notMem_tsupport (fun h => hxT (hsT h)),
        zero_smul, inner_zero_right, norm_zero]
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact mul_nonneg measureReal_nonneg (mul_nonneg hM0 (mul_nonneg (le_max_right _ _)
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (gN_nonneg _) _))))
  have hout : ‖cf D X Ψ Ψ' g‖ ≤ D.μG.real T' * (M' * Q) := by
    unfold cf mc
    rw [norm_inner_symm]
    show ‖⟪X.σ g (V D X Ψ), sigInt D X Ψ' X.w⟫_ℂ‖ ≤ _
    unfold sigInt
    rw [← integral_inner (V_int hΨ' hsΨ') _, ← smul_eq_mul (D.μG.real T'), ← integral_indicator_const _ hTm']
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hTm').2
      (integrableOn_const (D.haarG.finite_compact _ hT').ne enorm_ne_top)) ?_
    filter_upwards [ae_mem_gv D.haarG.conc] with y hy
    by_cases hyT : y ∈ T'
    · rw [Set.indicator_of_mem hyT, inner_smul_right, norm_mul]
      exact mul_le_mul (hM' _) (hinner y hy hyT) (norm_nonneg _) hM0'
    · rw [Set.indicator_of_notMem hyT,
        show Ψ' (Matrix.of y) = 0 from image_eq_zero_of_notMem_tsupport (fun h => hyT (hsT' h)),
        zero_smul, inner_zero_right, norm_zero]
  refine hout.trans (le_of_eq ?_)
  rw [hQ]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
