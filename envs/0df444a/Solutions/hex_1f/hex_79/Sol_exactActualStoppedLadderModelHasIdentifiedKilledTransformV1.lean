-- Prove2me | solution 1 for exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:54:58.937618+00:00
-- url     : https://prove2.me/submissions/6087da8f-5db7-4b84-b089-ea77148d9947

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

private theorem realActualInverseLadderStoppedLaplaceFromComplexRateV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (a b : ℝ) (k : ℂ) (s : NNReal)
    (hK : (∫ w, let t := inverseLocalTime L s w
      if t = ⊤ then (0:ℂ) else Complex.exp (-
        ((a:ℂ)*(↑((t.untopD 0:NNReal):ℝ):ℂ)+
          (b:ℂ)*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
      Complex.exp (-(↑(s:ℝ):ℂ)*k)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (w : Ω) := ((inverseLocalTime L s w).untopD 0,
      (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
    (∫ w, if (s:WithTop NNReal) < D w then
      Real.exp (-a*(Y w).1-b*(Y w).2) else 0 ∂P) =
      Real.exp (-(s:ℝ)*k.re) := by
  dsimp only
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let Y (w : Ω) := ((inverseLocalTime L s w).untopD 0,
    (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
  let f (w : Ω) : ℝ := if (s:WithTop NNReal) < D w then
    Real.exp (-a*(Y w).1-b*(Y w).2) else 0
  have hf : (∫ w, (f w:ℂ) ∂P) = Complex.exp (-(↑(s:ℝ):ℂ)*k) := by
    rw [← hK]
    apply integral_congr_ae
    filter_upwards [hM] with w hw
    let t := inverseLocalTime L s w
    have hi : (s:WithTop NNReal) < D w ↔ t ≠ ⊤ :=
      (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s
    change (↑(f w):ℂ) = (if t = ⊤ then (0:ℂ) else Complex.exp (-
        ((a:ℂ)*(↑((t.untopD 0:NNReal):ℝ):ℂ)+(b:ℂ)*(↑(runningMaximum X (t.untopD 0) w):ℂ))))
    by_cases he : t = ⊤
    · have hn : ¬ (s:WithTop NNReal) < D w := fun h => hi.mp h he
      have hzero : f w = 0 := if_neg hn
      rw [hzero,if_pos he,Complex.ofReal_zero]
    · have hs := hi.mpr he
      change (↑(if (s:WithTop NNReal) < D w then Real.exp (-a*(Y w).1-b*(Y w).2) else 0:ℝ):ℂ) = _
      rw [if_pos hs,if_neg he,Complex.ofReal_exp]
      have hH : ((Y w).2:ℝ) = runningMaximum X (t.untopD 0) w :=
        Real.coe_toNNReal _ (hw _)
      rw [hH]
      congr 1
      push_cast
      ring
  have hcast : (∫ w, (f w : ℂ) ∂P) = (((∫ w, f w ∂P) : ℝ) : ℂ) := by
    apply integral_ofReal
  rw [hcast] at hf
  have hp : 0 ≤ ∫ w, f w ∂P := by
    apply integral_nonneg
    intro w
    exact ite_nonneg (Real.exp_nonneg _) le_rfl
  have hh := congrArg norm hf
  change (∫ w, f w ∂P) = Real.exp (-(s:ℝ)*k.re)
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, neg_mul] using hh

private theorem stoppedPairLawsDetermineEachSurvivingJointLaplaceObservationV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (D : Ω → WithTop NNReal) (E : Γ → WithTop NNReal)
    (Y : NNReal → Ω → NNReal × NNReal) (Z : NNReal → Γ → NNReal × NNReal) :
    let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)
    let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤)
    Measurable A → Measurable B → Measure.map A P = Measure.map B Q →
    ∀ (a b : ℝ) (t : NNReal),
      (∫ w, if (t:WithTop NNReal) < D w then Real.exp (-a*((Y t w).1:ℝ)-b*((Y t w).2:ℝ)) else 0 ∂P) =
      (∫ w, if (t:WithTop NNReal) < E w then Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) else 0 ∂Q) := by
  dsimp only
  intro hA hB hLaw a b t
  let N := NNReal → WithTop NNReal × WithTop NNReal
  let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)
  let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤)
  let G (p : N) : ℝ := if (p t).1 = ⊤ then 0 else
    Real.exp (-a*(↑((p t).1.untopD 0:NNReal):ℝ)-b*(↑((p t).2.untopD 0:NNReal):ℝ))
  have hEval : Measurable (fun p : N => p t) := measurable_pi_apply t
  have hc : Measurable (fun z : WithTop NNReal => (↑(z.untopD 0:NNReal):ℝ)) :=
    NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)
  have hG : Measurable G := Measurable.ite
    (hEval.fst (measurableSet_singleton ⊤))
    measurable_const
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hc.comp hEval.fst)).sub (measurable_const.mul (hc.comp hEval.snd))))
  have hY (w : Ω) :
      (if (t:WithTop NNReal) < D w then Real.exp (-a*((Y t w).1:ℝ)-b*((Y t w).2:ℝ)) else 0) =
        G (A w) := by
    change _ = if (A w t).1 = ⊤ then 0 else
      Real.exp (-a*(↑((A w t).1.untopD 0:NNReal):ℝ)-b*(↑((A w t).2.untopD 0:NNReal):ℝ))
    by_cases h : (t:WithTop NNReal) < D w
    · have hA' : A w t = (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) := if_pos h
      rw [if_pos h,hA']
      have hne : ((Y t w).1:WithTop NNReal) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top _)
      rw [if_neg hne]
      simp only [WithTop.untopD_coe]
    · have hA' : A w t = (⊤,⊤) := if_neg h
      rw [if_neg h,hA']
      rfl
  have hZ (w : Γ) :
      (if (t:WithTop NNReal) < E w then Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) else 0) =
        G (B w) := by
    change _ = if (B w t).1 = ⊤ then 0 else
      Real.exp (-a*(↑((B w t).1.untopD 0:NNReal):ℝ)-b*(↑((B w t).2.untopD 0:NNReal):ℝ))
    by_cases h : (t:WithTop NNReal) < E w
    · have hB' : B w t = (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) := if_pos h
      rw [if_pos h,hB']
      have hne : ((Z t w).1:WithTop NNReal) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top _)
      rw [if_neg hne]
      simp only [WithTop.untopD_coe]
    · have hB' : B w t = (⊤,⊤) := if_neg h
      rw [if_neg h,hB']
      rfl
  calc
    _ = ∫ w, G (A w) ∂P := integral_congr_ae (Eventually.of_forall hY)
    _ = ∫ p, G p ∂(Measure.map A P) := (integral_map hA.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ p, G p ∂(Measure.map B Q) := by rw [hLaw]
    _ = ∫ w, G (B w) ∂Q := integral_map hB.aemeasurable hG.aestronglyMeasurable
    _ = _ := (integral_congr_ae (Eventually.of_forall hZ)).symm

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hZ : ∀ t, Measurable (Z t)) (hE : Measurable E)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-
          (a*(↑((t.untopD 0:NNReal):ℝ):ℂ)+
           b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(s:ℝ):ℂ)*κ a b)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L t w).untopD 0,
      (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal))
      else (⊤,⊤)
    let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A → Measure.map A P = Measure.map B Q →
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, if (t:WithTop NNReal) < E w then
        Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) else 0 ∂Q) =
      Real.exp (-(t:ℝ)*(κ a b).re) := by
  dsimp only
  intro hA hLaw a b ha hb t
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L t w).untopD 0,
    (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
  let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤)
  have hB : Measurable B := by
    apply measurable_pi_lambda
    intro t
    exact Measurable.ite (hE measurableSet_Ioi)
      ((WithTop.measurable_coe.comp (hZ t).fst).prodMk
        (WithTop.measurable_coe.comp (hZ t).snd)) measurable_const
  have hT := stoppedPairLawsDetermineEachSurvivingJointLaplaceObservationV1
    P Q D E Y Z hA hB hLaw
  have hk := realActualInverseLadderStoppedLaplaceFromComplexRateV1 P X L hM
    a b (κ a b) t (hκ a b (by simpa using ha) (by simpa using hb) t)
  exact (hT a b t).symm.trans hk
