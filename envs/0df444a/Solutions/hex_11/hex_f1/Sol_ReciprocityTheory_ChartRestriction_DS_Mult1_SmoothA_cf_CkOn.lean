-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.cf_CkOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:35.703653+00:00
-- url     : https://prove2.me/submissions/ba06a5c0-6160-4c28-abf8-c2944ec35e66

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_41.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_int
import Theorems.hex_64.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_transl
import Theorems.hex_e4.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ae_mem_gv
import Theorems.hex_1f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_aesm_of_contOn
import Theorems.hex_08.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_add_le
import Theorems.hex_b1.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_continuous
import Theorems.hex_32.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_mul_le
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_neg
import Theorems.hex_84.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_nonneg
import Theorems.hex_a1.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_inv_mem
import Theorems.hex_6c.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_inner_integral_left
import Theorems.hex_8c.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_norm_le_gN
import Theorems.hex_c9.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pint_contDiffOn
import Theorems.hex_89.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pint_integrable
import Theorems.hex_eb.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_adj
import Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_norm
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
theorem _root_.solution {Φ Φ' : Mat k r → ℂ} (hΦ' : TG Φ') :
    CkOn (⊤ : ℕ∞) (GV k r) (cf D X Φ Φ') := by
  intro g₀ hg₀
  have hμK : ∀ S : Set (Mt k r), IsCompact S → D.μG S < ∞ := D.haarG.finite_compact
  obtain ⟨R, hR⟩ := (hΦ'.2 : IsCompact (tsupport Φ')).exists_bound_of_continuousOn
    (gN_continuous (k := k) (r := r)).continuousOn
  set R₀ : ℝ := max R 0
  set c₀ : ℝ := gN g₀⁻¹
  have hc₀ : 0 ≤ c₀ := gN_nonneg _
  set δ : ℝ := 1 / (2 * (c₀ + 1))
  have hδ : 0 < δ := by positivity
  have hcδ : c₀ * δ ≤ 1 / 2 := by
    show c₀ * (1 / (2 * (c₀ + 1))) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set U : Set (Mt k r) := {g | gN (Matrix.of g - g₀) < δ}
  have hU : IsOpen U := isOpen_lt ((gN_continuous (k := k) (r := r)).comp
    ((continuous_id : Continuous fun g : Mt k r => (Matrix.of g : Mat k r)).sub continuous_const))
    continuous_const
  have hg₀U : (g₀ : Mt k r) ∈ U := by show gN (g₀ - g₀) < δ; simp [gN, hδ]
  set K : Set (Mt k r) := {y | gN (Matrix.of y : Mat k r) ≤ 2 * c₀ * R₀}
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le ((gN_continuous (k := k) (r := r)).comp
      (continuous_id : Continuous fun g : Mt k r => (Matrix.of g : Mat k r))) continuous_const)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 * c₀ * R₀, fun y hy =>
      mem_closedBall_zero_iff.2 ((norm_le_gN y).trans hy)⟩)
  set Ψ₁ : Mt k r × Mt k r → ℂ := fun p => conj (Φ' (Matrix.of p.1 * Matrix.of p.2))
  have hΨ₁m : ContDiff ℝ ninf (fun p : Mat k r × Mat k r => conj (Φ' (p.1 * p.2))) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      (hΦ'.1.comp ((mulLL.contDiff.comp contDiff_fst).clm_apply contDiff_snd))
  have hΨ₁ : ContDiff ℝ ninf Ψ₁ := hΨ₁m
  have hz : ∀ g ∈ U, ∀ y : Mt k r, (Matrix.of y : Mat k r) ∈ GV k r → y ∉ K → Ψ₁ (g, y) = 0 := by
    intro g hg y _ hyK
    by_contra hne
    apply hyK
    have h1 : Φ' (Matrix.of g * Matrix.of y) ≠ 0 := fun h0 => hne (by simp [Ψ₁, h0])
    have h2 : ‖gN (Matrix.of g * Matrix.of y)‖ ≤ R := hR _ (subset_tsupport _ h1)
    rw [Real.norm_of_nonneg (gN_nonneg _)] at h2
    have hg' : gN (Matrix.of g - g₀) < δ := hg
    have h3 : gN (g₀ * Matrix.of y) ≤ R₀ + δ * gN (Matrix.of y : Mat k r) := by
      have e : g₀ * Matrix.of y = Matrix.of g * Matrix.of y + (-(Matrix.of g - g₀)) * Matrix.of y := by
        rw [Matrix.neg_mul, Matrix.sub_mul]; abel
      rw [e]
      refine (gN_add_le _ _).trans (add_le_add (h2.trans (le_max_left _ _)) ?_)
      refine (gN_mul_le _ _).trans ?_
      rw [gN_neg]
      exact mul_le_mul_of_nonneg_right hg'.le (gN_nonneg _)
    have h4 : gN (Matrix.of y : Mat k r) ≤ c₀ * gN (g₀ * Matrix.of y) := by
      have e : (Matrix.of y : Mat k r) = g₀⁻¹ * (g₀ * Matrix.of y) := by
        rw [← Matrix.mul_assoc, gv_inv_mul hg₀, Matrix.one_mul]
      calc gN (Matrix.of y : Mat k r) = gN (g₀⁻¹ * (g₀ * Matrix.of y)) := by rw [← e]
        _ ≤ _ := gN_mul_le _ _
    show gN (Matrix.of y : Mat k r) ≤ 2 * c₀ * R₀
    have hy0 := gN_nonneg (Matrix.of y : Mat k r)
    have hR₀ : 0 ≤ R₀ := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h3 hc₀]
  set H₂ : Mt k r → ℂ := fun y => ⟪X.σ (Matrix.of y) X.w, V D X Φ⟫_ℂ
  have hH₂m : AEStronglyMeasurable H₂ D.μG :=
    aesm_of_contOn (f := fun z : Mat k r => ⟪X.σ z X.w, V D X Φ⟫_ℂ) D.haarG.conc
      ((X.rep.2.2 X.w).inner continuousOn_const)
  have hH₂b : ∀ᵐ y ∂D.μG, ‖H₂ y‖ ≤ ‖V D X Φ‖ := by
    filter_upwards [ae_mem_gv D.haarG.conc] with y hy
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [sig_norm hy, X.w_norm, one_mul]
  have hre : ∀ᵐ y ∂D.μG, |(H₂ y).re| ≤ ‖V D X Φ‖ := hH₂b.mono fun y hy => (Complex.abs_re_le_norm _).trans hy
  have him : ∀ᵐ y ∂D.μG, |(H₂ y).im| ≤ ‖V D X Φ‖ := hH₂b.mono fun y hy => (Complex.abs_im_le_norm _).trans hy
  have hrem := Complex.continuous_re.comp_aestronglyMeasurable hH₂m
  have himm := Complex.continuous_im.comp_aestronglyMeasurable hH₂m
  refine ⟨U, fun g => (∫ y, (H₂ y).re • Ψ₁ (g, y) ∂D.μG) + Complex.I * ∫ y, (H₂ y).im • Ψ₁ (g, y) ∂D.μG,
    hU, hg₀U, ?_, ?_⟩
  · have h1 := contDiffOn_infty.2 fun n => pint_contDiffOn hμK D.haarG.conc hrem hre hU hK n ℂ Ψ₁ hΨ₁ hz
    have h2 := contDiffOn_infty.2 fun n => pint_contDiffOn hμK D.haarG.conc himm him hU hK n ℂ Ψ₁ hΨ₁ hz
    exact h1.add (contDiffOn_const.mul h2)
  · intro g hgU hg
    have hdu : IsUnit (g : Mat k r).det := Matrix.isUnit_det_of_right_inverse (gv_mul_inv hg)
    have hcs : HasCompactSupport (fun x : Mat k r => Φ' (g * x)) := hΦ'.2.comp_homeomorph (lmulH hg)
    have hc' : Continuous (fun x : Mat k r => Φ' (g * x)) := hΦ'.1.continuous.comp (mulL g).continuous
    have i1 : Integrable (fun y => (H₂ y).re • Ψ₁ ((g : Mt k r), y)) D.μG :=
      pint_integrable hμK D.haarG.conc hrem hre hK (hΨ₁.continuous.comp
        (continuous_const.prodMk continuous_id)) (hz g hgU)
    have i2 : Integrable (fun y => (H₂ y).im • Ψ₁ ((g : Mt k r), y)) D.μG :=
      pint_integrable hμK D.haarG.conc himm him hK (hΨ₁.continuous.comp
        (continuous_const.prodMk continuous_id)) (hz g hgU)
    unfold cf mc
    rw [sig_adj hg, V_transl hΦ'.1.continuous hΦ'.2 (gv_inv_mem hg), Matrix.nonsing_inv_nonsing_inv _ hdu]
    show ⟪V D X (fun x => Φ' (g * x)), V D X Φ⟫_ℂ = (∫ y, (H₂ y).re • Ψ₁ ((g : Mt k r), y) ∂D.μG) +
      Complex.I * ∫ y, (H₂ y).im • Ψ₁ ((g : Mt k r), y) ∂D.μG
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    show ⟪sigInt D X _ X.w, V D X Φ⟫_ℂ = _
    unfold sigInt
    rw [inner_integral_left (V_int hc' hcs)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner_smul_left, Ψ₁, H₂, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im ⟪X.σ (Matrix.of y) X.w, V D X Φ⟫_ℂ]
    have e : (Matrix.of g : Mat k r) = g := rfl
    rw [e]
    ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
