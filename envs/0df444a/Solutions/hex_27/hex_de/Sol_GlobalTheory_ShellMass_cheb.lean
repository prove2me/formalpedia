-- Prove2me | solution 1 for GlobalTheory.ShellMass.cheb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:15.261154+00:00
-- url     : https://prove2.me/submissions/768fd089-d9d7-4d4f-b75d-d6446371c3f1

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_ShellMass_smoothOn_contDiffAt
import Theorems.hex_3b.hex_14.Thm_GlobalTheory_ShellMass_smoothOn_continuousOn
import Theorems.hex_03.hex_30.Thm_GlobalTheory_ShellMass_leviAt_add_ofFun
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_ShellMass_leviAt_rsmul
import Theorems.hex_ff.hex_26.Thm_GlobalTheory_ShellMass_leviAt_nonneg
import Theorems.hex_8f.hex_fd.Thm_GlobalTheory_ShellMass_isPsh_of_isPosPot
import Theorems.hex_bd.hex_22.Thm_GlobalTheory_ShellMass_maMeasure_null
import Theorems.hex_8b.hex_bc.Thm_GlobalTheory_ShellMass_trunc
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_ShellMass_iUnion_sub
import Theorems.hex_02.hex_31.Thm_GlobalTheory_ShellMass_monotone_sub
import Theorems.hex_f7.hex_d5.Thm_GlobalTheory_ShellMass_locDens_rsmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_85.Thm_GlobalTheory_T_mixed_integral_bound_scaled_potentials
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_f7.hex_3b.Thm_ReciprocityTheory_AnForm_M_smoothOnAlg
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.ShellMass
theorem _root_.solution {Z : Set X} {r : X → ℝ} {Om : LocPot X} (hB : IsBd A Z r Om) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin e → X → ℝ) (M R : ℝ), 1 ≤ M → 0 < R →
      (∀ i, A.Smooth (v i) ∧ (∀ x, -M ≤ v i x ∧ v i x ≤ 0) ∧ IsPsh A (Om.rsmul K + LocPot.ofFun (v i))) →
      maMeasure A (fun i => Om.rsmul K + LocPot.ofFun (v i)) {x | x ∉ Z ∧ r x < R}ᶜ ≤
        ENNReal.ofReal (C * M ^ e / R) := by
  obtain ⟨hZ, hZ0, hO, hOpos, hr, hre, hb, hri, c, hc, hps⟩ := hB
  have hOp := isPsh_of_isPosPot hOpos
  have hO' : IsPotential A (Om.rsmul K) := isPotentialRsmul A K Om hO
  have hOp' : IsPsh A (Om.rsmul K) := isPshRsmul A K Om (by linarith) hO hOp
  set Ω : Fin e → LocPot X := fun _ => Om.rsmul K with hΩ
  have hri' : MIntegrable A Ω (cut Z Set.univ r) := fun j S hS hSc => by
    have : IntegrableOn (fun y => K ^ e * (cut Z Set.univ r ((A.chart j).symm y) *
      locDens A (fun _ => Om) j y)) S := Integrable.const_mul (hri j S hS hSc) _
    refine this.congr_fun (fun y _ => ?_) hSc.measurableSet
    simp only [hΩ, locDens_rsmul]
    ring
  have hcm : Measurable (cut Z Set.univ r) := by
    unfold cut
    rw [Set.univ_inter, ← Set.piecewise_eq_indicator]
    exact (smoothOn_continuousOn hZ.isOpen_compl hr).measurable_piecewise continuousOn_const
      hZ.isOpen_compl.measurableSet
  obtain ⟨hΩf, hΩi⟩ := maMeasure_thm A Ω (fun _ => hO') (fun _ => hOp')
  have hci : Integrable (cut Z Set.univ r) (maMeasure A Ω) := (hΩi _ hcm).1.1 hri'
  set V := mInt A Ω fun _ => 1 with hV
  have hV0 : 0 ≤ V := mIntNonneg A Ω (fun _ => hO') (fun _ => hOp') _ fun _ => zero_le_one
  set J := ∫ x, (c * cut Z Set.univ r x + 1 / 4) ∂maMeasure A Ω with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => by
    have : 0 ≤ cut Z Set.univ r x := Set.indicator_nonneg
      (fun x hx => (Real.exp_pos 1).le.trans (hre x hx.2)) x
    positivity
  refine ⟨(J + e * V) / c, by positivity, fun v M R hM hR hv => ?_⟩
  set Ψ : Fin e → LocPot X := fun i => Om.rsmul K + LocPot.ofFun (v i) with hΨ
  have hΨ1 : ∀ i, IsPotential A (Ψ i) := fun i =>
    isPotentialAdd A _ _ hO' (isPotential_ofFun A _ (hv i).1)
  obtain ⟨hΨf, hΨi⟩ := maMeasure_thm A Ψ hΨ1 fun i => (hv i).2.2
  have key : ∀ n : ℕ, maMeasure A Ψ ({x | x ∉ Z ∧ r x < R + n} \ {x | x ∉ Z ∧ r x < R}) ≤
      ENNReal.ofReal ((J + e * V) / c * M ^ e / R) := by
    intro n
    have hcr : A.SmoothOn Zᶜ fun x => -c * r x := (smoothOnAlg A Zᶜ Zᶜ r r (-c) hr hr le_rfl).2
    obtain ⟨w, η, h1, h2, h3, h4, h5, h6, h7⟩ := trunc (M := c * (R + n) + 2) (u := fun x => -c * r x)
      (by have : 0 ≤ c * (R + n) := by positivity
          linarith) hZ hZ0 hO' hOp' hcr
      (fun x hx => by have := (Real.exp_pos 1).trans_le (hre x hx); nlinarith)
      (fun j y hy hn w => by
        have a1 := hps j y hy hn w
        rw [leviAt_add_ofFun hO j hy (smoothOn_contDiffAt hZ.isOpen_compl hcr j hy hn)] at a1
        rw [leviAt_rsmul]
        have a2 := leviAt_nonneg hOp j hy w
        nlinarith)
      (Or.inr fun a => by
        refine subset_trans (closure_mono fun x hx => ?_) (hb (a / c))
        refine ⟨hx.1, ?_⟩
        have := hx.2
        simp only at this ⊢
        rw [neg_le_neg_iff, le_div_iff₀ hc]
        linarith)
    have hwc : Continuous fun x => -w x :=
      (continuousOn_univ.1 (smoothOn_continuousOn isOpen_univ h1)).neg
    have hcl := GlobalTheory.T.mixed_integral_bound_scaled_potentials e X A (Om.rsmul K) w v M hM hO' hOp' h1 (fun x => (h3 x).2) h2 hv
    have hi1 := mIntegrableCont A Ψ hΨ1 _ hwc
    have hi2 := mIntegrableCont A Ω (fun _ => hO') _ hwc
    have b1 : mInt A Ω (fun x => -w x) ≤ J := by
      rw [(hΩi _ hwc.measurable).2 hi2]
      refine integral_mono_ae ((hΩi _ hwc.measurable).1.1 hi2)
        ((hci.const_mul c).add (integrable_const _)) ?_
      have hz : ∀ᵐ x ∂maMeasure A Ω, x ∉ Z :=
        measure_eq_zero_iff_ae_notMem.1 (maMeasure_null Ω hZ.measurableSet hZ0)
      filter_upwards [hz] with x hx
      have : cut Z Set.univ r x = r x := Set.indicator_of_mem (show x ∈ Set.univ ∩ Zᶜ from ⟨trivial, hx⟩) _
      rw [this]
      linarith [h7 x hx]
    have b2 : c * R * (maMeasure A Ψ).real ({x | x ∉ Z ∧ r x < R + n} \ {x | x ∉ Z ∧ r x < R}) ≤
        mInt A Ψ (fun x => -w x) := by
      rw [(hΨi _ hwc.measurable).2 hi1]
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => neg_nonneg.2 (h3 x).2) ((hΨi _ hwc.measurable).1.1 hi1) (c * R))
      refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity)
      have hx1 : R ≤ r x := not_lt.1 fun h => hx.2 ⟨hx.1.1, h⟩
      have hx2 : r x < R + n := hx.1.2
      have := h6 x hx.1.1 (by nlinarith)
      show c * R ≤ -w x
      rw [this]
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (maMeasure A Ψ) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hR, div_mul_eq_mul_div, le_div_iff₀ hc]
    have hMe : 0 ≤ M ^ e := by positivity
    have b3 : M ^ e * (mInt A Ω (fun x => -w x) + e * V) ≤ M ^ e * (J + e * V) := by gcongr
    have b4 : mInt A Ψ (fun x => -w x) ≤ M ^ e * (mInt A Ω (fun x => -w x) + e * V) := hcl
    rw [Measure.real] at b2
    nlinarith
  have hsub : {x | x ∉ Z ∧ r x < R}ᶜ ⊆
      Z ∪ ⋃ n : ℕ, ({x | x ∉ Z ∧ r x < R + n} \ {x | x ∉ Z ∧ r x < R}) := by
    intro x hx
    by_cases hz : x ∈ Z
    · exact Or.inl hz
    · rw [← Set.iUnion_diff, iUnion_sub]
      exact Or.inr ⟨hz, hx⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [maMeasure_null Ψ hZ.measurableSet hZ0, zero_add,
    Monotone.measure_iUnion fun n m h => Set.diff_subset_diff_left (monotone_sub Z r R h)]
  exact iSup_le key
end GlobalTheory.ShellMass
