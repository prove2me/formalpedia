-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_proof_4d56ac3fb060
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:25.276997+00:00
-- url     : https://prove2.me/submissions/1921737e-6ca4-406c-beb0-2b7822dd5e87

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Theorems.hex_92.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_sheet_identity_ed60f1ec7bb6
import Theorems.hex_62.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb
import Theorems.hex_43.hex_92.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf
import Theorems.hex_eb.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_integrable_of_dom_4057c53427fd
import Theorems.hex_d3.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd
import Theorems.hex_7b.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_integral_combo_56445dadca84
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a6.hex_38.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_analyticAt_of_isSheetAt_53bfd87cf7f8
import Theorems.hex_96.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_integrable_chartDens_a8487f280a6d
import Theorems.hex_6b.hex_be.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_maDens_cons_eq_zero_7292b531e842
import Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_58.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HessCCompPluri_proof_738153eeeb36
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55
import Theorems.hex_62.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_continuous_dualNorm_d0655469d688
import Theorems.hex_80.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_hasCompactSupport_bc9ece2fd11b
import Theorems.hex_2c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_isCompact_sublevel_b5ec35a73f83
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3
import Theorems.hex_61.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_smoothTransition_deriv_bound_7ff97014ece1
import Theorems.hex_a1.hex_96.Thm_P2M_GroundTheory_Heights__Heights_smoothTransition_eventually_const_a4054d9cca03
import Theorems.hex_c3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_vecCons_comp_613af14c7f72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceCutChain
theorem _root_.solution (hM : ChartMassCompact.Statement) (hLI : LogIntegrable.Statement) :
    SliceCutChain.Statement := by
  intro n e h J F u ℓ k hJ hF hu hℓ
  obtain ⟨hI, hdim, hsl⟩ := SliceIdeal.proof n (e + 1) J F ℓ hJ hF hℓ
  have huI := hsl u hu
  set I := J ⊔ Ideal.span {linForm ℓ - 1} with hIdef
  unfold varInt
  split_ifs with hA
  swap
  · simp
  unfold chartInt
  set A := hA.choose with hAdef
  have hAf : IsFiniteProjection I A := hA.choose_spec
  have hfin : ∀ y, (fibre I A y).Finite := fun y => (FibreBound.proof n (e + 1) I A hI hdim hAf y).2.1
  have hne : ∀ x ∈ zeroSet I, x ≠ 0 := by
    intro x hx h0
    have := hx _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (linForm ℓ - 1)))
    subst h0
    simp [linForm] at this

  have hTs : SmoothNear (zeroSet I) (fun x => Real.log (h.dualNorm x)) :=
    ⟨{0}ᶜ, isOpen_compl_singleton, fun x hx => hne x hx, contDiffOn_log_dualNorm h⟩
  have hT2s : SmoothNear (zeroSet I) (fun x => Real.log (h.dualNorm x) ^ 2 / 2) :=
    ⟨{0}ᶜ, isOpen_compl_singleton, fun x hx => hne x hx, ((contDiffOn_log_dualNorm h).pow 2).div_const 2⟩
  have hω : ∀ i : Fin (e + 1), SmoothNear (zeroSet I)
      ((fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i) := fun _ => hTs
  have hcons : ∀ f : (Fin n → ℂ) → ℝ, SmoothNear (zeroSet I) f → ∀ i, SmoothNear (zeroSet I)
      ((vecCons f fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i) := by
    intro f hf i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hf
    · simpa using hTs
  have hΦ1 := hcons _ (smoothNear_of_contDiff (SliceCut.contDiff h k))
  have hΦ2 := hcons _ hT2s

  have hTc : ContinuousOn (fun x => Real.log (h.dualNorm x)) (zeroSet I) :=
    (contDiffOn_log_dualNorm h).continuousOn.mono fun x hx => hne x hx
  have hTm : Measurable (fun x : Fin n → ℂ => Real.log (h.dualNorm x)) :=
    Real.measurable_log.comp (SliceCut.continuous_dualNorm h).measurable
  have hLm : Measurable (fun x : Fin n → ℂ => Real.log ‖linEval u x‖) := by
    refine Real.measurable_log.comp (Continuous.measurable ?_)
    unfold linEval
    fun_prop
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨-, hτ1⟩ := contDiff_infty_iff_deriv.1 hsm
  obtain ⟨-, hτ2⟩ := contDiff_infty_iff_deriv.1 hτ1
  have hτ1c := hτ1.continuous
  have hτ2c := hτ2.continuous
  obtain ⟨Cτ, hCτ0, hCτ⟩ := smoothTransition_deriv_bound
  have hd0 : ∀ r, r ∉ Set.Icc (0 : ℝ) 1 → deriv Real.smoothTransition r = 0 := by
    intro r hr
    obtain ⟨c, hc⟩ := smoothTransition_eventually_const hr
    rw [hc.deriv_eq, deriv_const]
  have hd1 : ∀ r, r ∉ Set.Icc (0 : ℝ) 1 → deriv (deriv Real.smoothTransition) r = 0 := by
    intro r hr
    have hev : deriv Real.smoothTransition =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with r' hr'
      exact hd0 r' hr'
    rw [hev.deriv_eq, deriv_const]
  have ham : Measurable (fun x : Fin n → ℂ => 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1)) :=
    measurable_const.sub (hTm.div_const _)
  have hacont : ContinuousOn (fun x : Fin n → ℂ => 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1)) (zeroSet I) :=
    continuousOn_const.sub (hTc.div_const _)

  set E := Real.exp (2 * ((k : ℝ) + 1)) with hE
  obtain ⟨R, hR⟩ := (SliceCut.isCompact_sublevel h E).isBounded.subset_closedBall 0
  have hband : ∀ x, 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 →
      h.dualNorm x ≤ E ∧ |Real.log (h.dualNorm x)| ≤ 2 * ((k : ℝ) + 1) := by
    intro x hx
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨h0, h1⟩ := hx
    have ht1 : (k : ℝ) + 1 ≤ Real.log (h.dualNorm x) := by
      have : 1 ≤ Real.log (h.dualNorm x) / ((k : ℝ) + 1) := by linarith
      rwa [le_div_iff₀ hk, one_mul] at this
    have ht2 : Real.log (h.dualNorm x) ≤ 2 * ((k : ℝ) + 1) := by
      have : Real.log (h.dualNorm x) / ((k : ℝ) + 1) ≤ 2 := by linarith
      rwa [div_le_iff₀ hk] at this
    have hpos : 0 < h.dualNorm x := by
      by_contra hn
      have h00 : h.dualNorm x = 0 := le_antisymm (not_lt.mp hn) (Real.sqrt_nonneg _)
      rw [h00, Real.log_zero] at ht1
      linarith
    exact ⟨(Real.log_le_iff_le_exp hpos).mp ht2, abs_le.mpr ⟨by linarith, ht2⟩⟩
  have hcs : ∀ W : (Fin n → ℂ) → ℝ,
      (∀ x, 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1) ∉ Set.Icc (0 : ℝ) 1 → W x = 0) → HasCompactSupport W :=
    fun W hW => HasCompactSupport.intro (SliceCut.isCompact_sublevel h E) fun x hx =>
      hW x fun hb => hx (hband x hb).1
  have hfk0 : ∀ x, E < h.dualNorm x → sliceCut h k x = 0 := by
    intro x hx
    unfold sliceCut
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hpos : 0 < h.dualNorm x := (Real.exp_pos _).trans hx
    have hlog : 2 * ((k : ℝ) + 1) < Real.log (h.dualNorm x) := by
      rw [Real.lt_log_iff_exp_lt hpos]; exact hx
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [sub_nonpos, le_div_iff₀ hk]
    linarith

  have hsheet : ∀ y, ∀ x ∈ fibre I A y, ∀ s, IsSheetAt I A x s →
      A *ᵥ x = y ∧ s y = x ∧ x ≠ 0 ∧ ContDiffAt ℝ 2 s y := by
    intro y x hx s hs
    obtain ⟨hxz, hxy⟩ := hx
    have han := CutOffBoundaryBound.analyticAt_of_isSheetAt hs
    obtain ⟨U, -, -, -, hsx, -⟩ := hs
    subst hxy
    exact ⟨rfl, hsx, hne x hxz, han.contDiffAt.restrict_scalars ℝ⟩
  have hvan : ∀ y, ∀ x ∈ fibre I A y, ∀ s, IsSheetAt I A x s → x ∉ Metric.closedBall (0 : Fin n → ℂ) R →
      maDens (fun i => (vecCons (sliceCut h k) fun _ x => Real.log (h.dualNorm x) :
        Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y = 0 := by
    intro y x hx s hs hxR
    obtain ⟨-, hsx, -, hsd⟩ := hsheet y x hx s hs
    have hxE : E < h.dualNorm x := by
      by_contra hc
      exact hxR (hR (not_lt.mp hc))
    have hcont : ContinuousAt (fun w => h.dualNorm (s w)) y :=
      (SliceCut.continuous_dualNorm h).continuousAt.comp hsd.continuousAt
    have hO : ∀ᶠ w in 𝓝 y, E < h.dualNorm (s w) :=
      hcont.tendsto.eventually (lt_mem_nhds (show E < h.dualNorm (s y) by rw [hsx]; exact hxE))
    rw [vecCons_comp]
    refine CutOffBoundaryBound.maDens_cons_eq_zero _ _ y ?_
    filter_upwards [hO] with w hw
    exact hfk0 (s w) hw

  refine SliceCutChain.integral_combo ?_ ?_ ?_ ?_ ?_ _ _ ?_
  · exact CutOffBoundaryBound.integrable_chartDens hM hI hdim hAf hTc hΦ1
      (Or.inr ⟨0, by simpa using SliceCut.hasCompactSupport h k⟩)
  · refine SliceCutChain.integrable_of_dom (M := 1)
      (SheetSumMeasurable.proof n (e + 1) I A _ _ hI hdim hAf hLm hΦ1).1
      (hM n (e + 1) I A _ _ hI hdim hAf hTc hΦ1 (Or.inr ⟨0, by simpa using SliceCut.hasCompactSupport h k⟩))
      (hLI n (e + 1) I A u _ R hI hdim hAf huI hΦ1)
      (SliceCutChain.abs_chartDens_le_add hfin _ _ _ _ 1 fun y x hx s hs => ?_)
    by_cases hxR : x ∈ Metric.closedBall (0 : Fin n → ℂ) R
    · rw [Set.indicator_of_mem hxR, one_mul]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [hvan y x hx s hs hxR]
      simp
  · refine SliceCutChain.integrable_of_dom (M := Cτ)
      (SheetSumMeasurable.proof n (e + 1) I A _ _ hI hdim hAf
        ((hTm.sub hLm).mul (hτ1c.measurable.comp ham)) hω).1
      (hM n (e + 1) I A (fun x => Real.log (h.dualNorm x) *
          deriv Real.smoothTransition (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1))) _ hI hdim hAf
        (hTc.mul (hτ1c.comp_continuousOn hacont)) hω
        (Or.inl (hcs _ fun x hb => by simp [hd0 _ hb])))
      (hLI n (e + 1) I A u _ R hI hdim hAf huI hω)
      (SliceCutChain.abs_chartDens_le_add hfin _ _ _ _ Cτ fun y x hx s hs =>
        SliceCutChain.term_dom (Metric.closedBall 0 R)
          (fun x => 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1)
          (fun x => Real.log (h.dualNorm x)) (fun x => Real.log ‖linEval u x‖)
          (fun x => deriv Real.smoothTransition (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1))) Cτ _ x
          (fun hb => hd0 _ hb) (fun hb => hR (hband x hb).1) (fun _ => (hCτ _).1) hCτ0)
  · refine SliceCutChain.integrable_of_dom (M := Cτ)
      (SheetSumMeasurable.proof n (e + 1) I A _ _ hI hdim hAf
        ((hTm.sub hLm).mul (hτ2c.measurable.comp ham)) hΦ2).1
      (hM n (e + 1) I A (fun x => Real.log (h.dualNorm x) *
          deriv (deriv Real.smoothTransition) (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1))) _ hI hdim hAf
        (hTc.mul (hτ2c.comp_continuousOn hacont)) hΦ2
        (Or.inl (hcs _ fun x hb => by simp [hd1 _ hb])))
      (hLI n (e + 1) I A u _ R hI hdim hAf huI hΦ2)
      (SliceCutChain.abs_chartDens_le_add hfin _ _ _ _ Cτ fun y x hx s hs =>
        SliceCutChain.term_dom (Metric.closedBall 0 R)
          (fun x => 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1)
          (fun x => Real.log (h.dualNorm x)) (fun x => Real.log ‖linEval u x‖)
          (fun x => deriv (deriv Real.smoothTransition) (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1))) Cτ _ x
          (fun hb => hd1 _ hb) (fun hb => hR (hband x hb).1) (fun _ => (hCτ _).2) hCτ0)
  · refine SliceCutChain.integrable_of_dom (M := Cτ * (2 * ((k : ℝ) + 1)))
      (SheetSumMeasurable.proof n (e + 1) I A _ _ hI hdim hAf
        (((hTm.sub hLm).mul (hτ2c.measurable.comp ham)).mul hTm) hω).1
      (hM n (e + 1) I A (fun x => Real.log (h.dualNorm x) *
          (deriv (deriv Real.smoothTransition) (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1)) *
            Real.log (h.dualNorm x))) _ hI hdim hAf
        (hTc.mul ((hτ2c.comp_continuousOn hacont).mul hTc)) hω
        (Or.inl (hcs _ fun x hb => by simp [hd1 _ hb])))
      (hLI n (e + 1) I A u _ R hI hdim hAf huI hω)
      (SliceCutChain.abs_chartDens_le_add hfin _ _ _ _ _ fun y x hx s hs => ?_)
    have H := SliceCutChain.term_dom (Metric.closedBall 0 R)
      (fun x => 2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1)
      (fun x => Real.log (h.dualNorm x)) (fun x => Real.log ‖linEval u x‖)
      (fun x => deriv (deriv Real.smoothTransition) (2 - Real.log (h.dualNorm x) / ((k : ℝ) + 1)) *
        Real.log (h.dualNorm x)) (Cτ * (2 * ((k : ℝ) + 1)))
      (maDens (fun i => (fun _ x => Real.log (h.dualNorm x) : Fin (e + 1) → (Fin n → ℂ) → ℝ) i ∘ s) y) x
      (fun hb => by simp only [hd1 _ hb, zero_mul]) (fun hb => hR (hband x hb).1)
      (fun hb => by
        rw [abs_mul]
        exact mul_le_mul (hCτ _).2 (hband x hb).2 (abs_nonneg _) hCτ0)
      (by positivity)
    convert H using 2
    ring
  · intro y
    unfold chartDens
    refine SliceCutChain.sheetSum_combo (hfin y) _ _ _ _ _ _ _ fun x hx s hs => ?_
    obtain ⟨-, hsx, hx0, hsd⟩ := hsheet y x hx s hs
    have key := SliceCutChain.sheet_identity h k s y (by rw [hsx]; exact hx0) hsd
    rw [hsx] at key
    beta_reduce
    rw [key]
    ring
end SliceCutChain
end GroundTheory.Heights₂.Heights
