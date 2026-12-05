-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSurvivalScaleFromPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:42.822854+00:00
-- url     : https://prove2.me/submissions/b8899c3a-e2a7-4f60-a270-5a7262fffaca

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_ce.hex_63.Thm_Kyprianou_Ch08_StageB_positiveSourceTripletSlopeV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (hDrift : DriftsToPositiveInfinity P D.X) :
    ∃ d : ℝ, HasPositiveFiniteRightPsiSlope ψ d ∧
      ∀ x : ℝ, 0 ≤ x → (P {w | NeverNegative D.X x w}).toReal = d * W 0 x := by
  classical
  have hPsi (b : ℝ) (hb : 0 ≤ b) :
      ψ b = tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure b := by
    have hm := (hψ b 1 hb (by norm_num)).2
    change ψ b = Real.log (∫ w, Real.exp (b * D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at hm
    rw [(source_result81_law_positive_mgf Ω P D 1 b hb).2] at hm
    simpa using hm
  have h0 : ψ 0 = 0 := by simp [hPsi 0 le_rfl, tripletLaplace]
  obtain ⟨d, hdp, hdt⟩ := positiveSourceTripletSlopeV1 Ω P D hDrift
  have hd : HasPositiveFiniteRightPsiSlope ψ d := by
    refine ⟨hdp, hdt.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    rw [h0, sub_zero, hPsi b hb'.le]
  obtain ⟨ψ',W',hψ',hW',_,hDown,_,_⟩ := source_result8_1_v2 Ω P D
  have hEqψ (b : ℝ) (hb : 0 ≤ b) : ψ b = ψ' b :=
    (hψ b 1 hb (by norm_num)).2.trans (hψ' b 1 hb (by norm_num)).2.symm
  have hd' : HasPositiveFiniteRightPsiSlope ψ' d := by
    refine ⟨hd.1, hd.2.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    rw [← hEqψ b hb'.le, ← hEqψ 0 le_rfl]
  have hPhi : Phi ψ 0 = Phi ψ' 0 := by
    unfold Phi
    congr 1
    ext b
    constructor <;> rintro ⟨hb, h⟩
    · exact ⟨hb, (hEqψ b hb).symm.trans h⟩
    · exact ⟨hb, (hEqψ b hb).trans h⟩
  have h0W := hW 0 le_rfl
  have h0W' := hW' 0 le_rfl
  have hCont := h0W.2.2.2.1
  have hCont' := h0W'.2.2.2.1
  have hWEqPos : Set.EqOn (W 0) (W' 0) (Ioi (0 : ℝ)) := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq (W 0) (W' 0) (Phi ψ 0)
      (hCont.mono Ioi_subset_Ici_self) (hCont'.mono Ioi_subset_Ici_self)
      (fun x _ => h0W.2.2.1 x) (fun x _ => h0W'.2.2.1 x)
    intro b hb
    have hb0 : 0 ≤ b := h0W.1.2.1.1.trans hb.le
    have h1 := h0W.2.2.2.2.2 b hb0 hb
    have h2 := h0W'.2.2.2.2.2 b hb0 (hPhi ▸ hb)
    refine ⟨h1.1, h2.1, ?_⟩
    rw [h1.2, h2.2, hEqψ b hb0]
  have hWEq := hWEqPos.of_subset_closure hCont hCont' Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨F,A,hPath,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  obtain ⟨S, hSC, hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : Countable S := hSC.to_subtype
  let I := {u : S // 0 < u.1}
  let B : Set Ω := {w | ∀ u : I, 0 ≤ x + A.X u.1.1 w}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ u : I, {w | 0 ≤ x + A.X u.1.1 w} by ext w; simp [B]]
    exact MeasurableSet.iInter fun u => measurableSet_le measurable_const
      (measurable_const.add ((A.adapted _).mono (F.le _) le_rfl))
  have hEvent : {w | NeverNegative D.X x w} =ᵐ[P] B := by
    filter_upwards [hPath] with w hw
    change NeverNegative D.X x w = (∀ u : I, 0 ≤ x + A.X u.1.1 w)
    rw [show NeverNegative D.X x w = NeverNegative A.X x w by
      unfold NeverNegative; simp only [hw]]
    exact propext (neverNegative_iff_densePositiveV1 A.X x w S hSD (A.rightCont w))
  have hTau (w : Ω) : tauMinus (shifted D.X x) 0 w = ⊤ ↔ NeverNegative D.X x w := by
    constructor
    · intro h t ht
      by_contra! hn
      have hMem : (t : WithTop ℝ≥0) ∈ {v : WithTop ℝ≥0 | ∃ u : ℝ≥0,
          0 < u ∧ (u : WithTop ℝ≥0) = v ∧ shifted D.X x u w < 0} := ⟨t,ht,rfl,hn⟩
      have hh := (sInf_le hMem).trans_lt (WithTop.coe_lt_top t)
      exact (ne_of_lt hh) h
    · intro h
      have he : {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧
          (u : WithTop ℝ≥0) = v ∧ shifted D.X x u w < 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro v ⟨u,hu,rfl,hn⟩
        exact (not_lt_of_ge (h u hu)) hn
      rw [tauMinus, he, sInf_empty]
  have hi : (fun w => discountedAt 0 (tauMinus (shifted D.X x) 0 w)) =ᵐ[P]
      Bᶜ.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hEvent] with w hw
    change (NeverNegative D.X x w = (w ∈ B)) at hw
    by_cases h : w ∈ B
    · have hN : NeverNegative D.X x w := hw.mpr h
      rw [(hTau w).mpr hN]
      simp [discountedAt, h]
    · have hn : tauMinus (shifted D.X x) 0 w ≠ ⊤ := fun ht => h (hw.mp ((hTau w).mp ht))
      rw [indicator_of_mem (show w ∈ Bᶜ from h)]
      generalize tauMinus (shifted D.X x) 0 w = z at hn ⊢
      cases z with
      | top => exact (hn rfl).elim
      | coe t => simp [discountedAt]
  have hSurv : downExpectation P D.X 0 x = 1 - (P B).toReal := by
    unfold downExpectation
    rw [integral_congr_ae hi, integral_indicator_const 1 hB.compl, smul_eq_mul, mul_one, measureReal_def,
      measure_compl hB (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one : P B ≤ 1) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [measure_congr hEvent]
  have hs := hDown x d hd'
  rw [hSurv] at hs
  rw [hWEq hx]
  linarith
