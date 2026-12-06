-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_3_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:56:45.601049+00:00
-- url     : https://prove2.me/submissions/3271c5e4-8ef8-49be-b57f-59fb147f03c3

import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_8e.hex_f0.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_ii_v2
import Theorems.hex_e1.hex_16.Thm_Kyprianou_Ch09_sourceSpectrallyNegativeModelToChapterEightV1
import Theorems.hex_bb.hex_05.Thm_Kyprianou_Ch09_sourceScaleFamilyReconcilesAtFixedRateV1
import Theorems.hex_63.hex_1c.Thm_Kyprianou_Ch09_McKean_sourcePositiveDiscountWh
import Theorems.hex_b4.hex_36.Thm_Kyprianou_Ch09_sourceZeroDiscountWhFromSurvivalV1
import Theorems.hex_62.hex_44.Thm_Kyprianou_Ch09_McKean_mckean93EsscherNormalisation
import Theorems.hex_08.hex_bb.Thm_Kyprianou_Ch09_McKean_mckean93SameSourcePrice
import Theorems.hex_5d.hex_4d.Thm_Kyprianou_Ch08_StageB_positiveDriftZeroPhiFromUpperPassageV1
import Theorems.hex_79.hex_5c.Thm_Kyprianou_Ch09_convexPositiveDiscountTransformThresholdV1
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution : Kyprianou.Ch09.spectrallyNegativeMckeanScaleV2 := by
  intro Ω E _ _ P _ ν _ F X e q K ψ W φ hX he hK hDom hSN hψ hφ hW W₁ m z
  have hq : 0 ≤ q := hDom.2.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  have hψE (b : ℝ) (hb : 0 ≤ b) : cgf (X 1) P b = ψ b := by
    unfold cgf mgf
    rw [(hψ b hb 1).2,Real.log_exp,NNReal.coe_one,one_mul]
  have hψ₀ : ψ 0 = 0 := by rw [← hψE 0 le_rfl]; simp [cgf,mgf]
  have hDr (h : q = 0) : ∀ᵐ w ∂P, Tendsto (fun t => X t w) atTop atTop :=
    (hDom.2.resolve_left (fun hq => hq.ne' h)).2
  have hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t => X t w)) := by
    intro hA
    have hNon : ∀ᵐ w ∂P, ∀ t, X t w ≤ 0 := hA.mono (fun w hw t => by
      simpa only [hX.1.start_zero,Pi.zero_apply] using hw (show (0 : ℝ≥0) ≤ t from zero_le))
    rcases eq_or_lt_of_le hq with h | h
    · have hBad : ∀ᵐ w ∂P, False := by
        filter_upwards [hNon,hDr h.symm] with w hn hd
        obtain ⟨t,ht⟩ := (tendsto_atTop_atTop.mp hd) 1
        exact (not_le_of_gt zero_lt_one) ((ht t le_rfl).trans (hn t))
      exact IsProbabilityMeasure.ne_zero P (by simpa using hBad)
    · have hE : (∫ w, Real.exp (φ * X 1 w) ∂P) ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        apply integral_mono_ae (hψ φ hφ.1 1).1 (integrable_const _)
        filter_upwards [hNon] with w hw
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hφ.1 (hw 1))
      rw [(hψ φ hφ.1 1).2,NNReal.coe_one,one_mul,hφ.2.1] at hE
      exact (Real.one_lt_exp_iff.mpr h).not_ge (by simpa using hE)
  obtain ⟨D,hDX,hDψ⟩ := Kyprianou.Ch09.sourceSpectrallyNegativeModelToChapterEightV1 P F X ψ hX hSN hψ hNot
  have hConv := source_result81_law_laplace_convex Ω P D ψ hDψ
  obtain ⟨V₀,hV₀,_⟩ := source_result81_scale_exists_positive Ω P D ψ hDψ
  have hRoots (r : ℝ) (hr : 0 ≤ r) : PhiIsLargestRoot ψ r := (hV₀ r hr).1
  have hPhi : Phi ψ q = φ := by
    have hr := hRoots q hq
    exact le_antisymm (hφ.2.2 _ hr.2.1.1 hr.2.1.2) (hr.2.2 _ ⟨hφ.1,hφ.2.1⟩)
  have hMdom : Ioi (0 : ℝ) ⊆ interior (integrableExpSet (X 1) P) := by
    apply interior_maximal _ isOpen_Ioi
    intro b hb
    exact (hψ b hb.le 1).1
  have hAna : AnalyticOnNhd ℝ ψ (Ioi 0) :=
    (analyticOnNhd_cgf.mono hMdom).congr isOpen_Ioi (fun b hb => hψE b hb.le)
  have hCut (r b : ℝ) (hr : 0 < r) (hb : 0 ≤ b) : Phi ψ r < b ↔ r < ψ b := by
    have hRoot := (hRoots r hr.le).2.1
    exact Kyprianou.Ch09.convexPositiveDiscountTransformThresholdV1 ψ r (Phi ψ r)
      hConv hψ₀ hr hRoot.1 hRoot.2 b hb
  have hPhiZero (h : q = 0) : Phi ψ 0 = 0 := by
    apply positiveDriftZeroPhiFromUpperPassageV1 P D ψ hDψ
    simpa only [DriftsToPositiveInfinity,hDX] using hDr h
  have hPosZero (h : q = 0) (b : ℝ) (hb : 0 < b) : 0 < ψ b := by
    by_contra! hn
    have hB : b ≤ Phi ψ 1 := by
      by_contra! ht
      have hh := (hCut 1 b zero_lt_one hb.le).1 ht
      exact (not_le_of_gt hh) (hn.trans zero_le_one)
    have hCont : ContinuousOn ψ (Icc b (Phi ψ 1)) :=
      hAna.continuousOn.mono (fun _ hu => hb.trans_le hu.1)
    have hEnd : ψ (Phi ψ 1) = 1 := (hRoots 1 zero_le_one).2.1.2
    obtain ⟨a,ha,ha0⟩ := intermediate_value_Icc hB hCont
      (show (0 : ℝ) ∈ Icc (ψ b) (ψ (Phi ψ 1)) from ⟨hn,hEnd.symm ▸ zero_le_one⟩)
    have ha' := (hRoots 0 le_rfl).2.2 a ⟨(hb.trans_le ha.1).le,ha0⟩
    rw [hPhiZero h] at ha'
    exact (hb.trans_le ha.1).not_ge ha'
  have hScaleD : IsScaleTransformDomainBridge ψ q := by
    refine ⟨hRoots q hq,?_⟩
    intro b hb
    by_cases h : q = 0
    · rw [h,hPhiZero h]
      refine ⟨hPosZero h b,?_⟩
      intro hPos
      refine lt_of_le_of_ne hb ?_
      intro hZero
      rw [←hZero,hψ₀] at hPos
      exact (lt_irrefl 0) hPos
    · exact hCut q b (lt_of_le_of_ne hq (Ne.symm h)) hb
  obtain ⟨V,hV,hVW,hVPos⟩ := Kyprianou.Ch09.sourceScaleFamilyReconcilesAtFixedRateV1 P D ψ hDψ q W hW hScaleD
  obtain ⟨F',A,hAX,hAψ⟩ := source_result81_filtered_avram_model Ω P D ψ hDψ
  rw [hDX] at hAX
  have hAConv : ConvexOn ℝ (Ici 0) A.ψ :=
    hConv.congr (fun b hb => (hAψ b hb).symm)
  have hDiff := (hAna 1 (show 1 ∈ Ioi (0 : ℝ) from mem_Ioi.mpr zero_lt_one)).differentiableAt
  have hDer : deriv A.ψ 1 = deriv ψ 1 := by
    have hNear : ∀ᶠ b : ℝ in 𝓝 1, b ∈ Ioi 0 := Ioi_mem_nhds zero_lt_one
    have hEq : A.ψ =ᶠ[𝓝 1] ψ := hNear.mono fun b hb => hAψ b (mem_Ioi.mp hb).le
    exact Filter.EventuallyEq.deriv_eq hEq
  have wh {G : Type} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
      (u : G → WithTop ℝ≥0) (r : ℝ) (hu : AEMeasurable u μ)
      (hGu : McKeanDomain P μ X r u) (hr : 0 < r) :
      Phi ψ r*(r-ψ 1)*killedInfimumMoment P μ X u = r*(Phi ψ r-1) ∧
      (r = ψ 1 → 0 < deriv ψ 1 →
        killedInfimumMoment P μ X u = r/(Phi ψ r*deriv ψ 1)) := by
    have hVφ := (hRoots r hr.le).2.1
    have hPφ : 0 < Phi ψ r := lt_of_le_of_ne hVφ.1 (fun h => by
      have hR := hVφ.2
      rw [← h,hψ₀] at hR
      exact hr.ne' hR.symm)
    have hCutA : A.ψ (Phi ψ r) = r := (hAψ _ hVφ.1).trans hVφ.2
    obtain ⟨hWH,hCritical⟩ := Kyprianou.Ch09.McKean.sourcePositiveDiscountWh P μ F F' X u r (Phi ψ r)
      hX hu hGu A hAX hr hPφ hCutA hAConv
    refine ⟨?_,?_⟩
    · simpa only [hAψ 1 zero_le_one,one_mul,killedInfimumMoment] using hWH 1 zero_lt_one
    · intro hEq hSlope
      simpa only [hDer,one_mul,killedInfimumMoment] using
        hCritical 1 zero_lt_one (hEq.trans (hAψ 1 zero_le_one).symm) (hDer.symm ▸ hSlope)
  have hWH (h : 0 < q) := (wh ν e q he hDom h).1
  have hCritical (h : 0 < q) := (wh ν e q he hDom h).2
  have hZero (h : q = 0) : m * ψ 1 = esscherDownCoefficient ψ 0 q := by
    rw [h]
    exact Kyprianou.Ch09.sourceZeroDiscountWhFromSurvivalV1 P ν F X e ψ hX he (h ▸ hDom)
      D hDX hDψ V hV (hVPos 0 1 le_rfl zero_lt_one) (hPhiZero h) (hPosZero h 1 zero_lt_one)
  obtain ⟨hNorm,hNoncrit,hCrit⟩ := Kyprianou.Ch09.McKean.mckean93EsscherNormalisation
    ψ m q hq hψ₀ hConv hDiff hRoots hCut hPosZero hWH hCritical hZero
  have hPrice := Kyprianou.Ch09.McKean.mckean93SameSourcePrice P ν F X e q K ψ W
    hX he hK hDom D hDX hDψ V hV hVW hNorm
  have hm : 0 < m := hPrice.1
  refine ⟨hPrice, ?_, ?_⟩
  · intro hφ' hNe
    have hh := hNoncrit (hPhi.trans_ne hφ') hNe
    rw [hPhi] at hh
    change Real.log (K*m) = _
    rw [hh]
    congr 1
    ring
  · intro heq hqP hDerP
    have hz : Real.exp z = K*m := Real.exp_log (mul_pos hK hm)
    rw [hz,hCrit heq hqP hDerP,mul_div_assoc]
