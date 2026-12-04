-- Prove2me | solution 1 for actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:03:17.310285+00:00
-- url     : https://prove2.me/submissions/b9f7d825-bd32-41d5-a821-9a655a88d374

import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_ee.hex_89.Thm_timeNormalizedOriginalSelectedUpcrossingKernelV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem canonicalLeftVersionAndPrefixBoundsOfRealLevyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    Kyprianou.Ch05.IsLeftLimitVersion P X (fun t w => Function.leftLim (fun r => X r w) t) ∧
      (∀ᵐ w ∂P, X 0 w = 0 ∧
        (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
          (𝓝 (Function.leftLim (fun s => X s w) t))) ∧
        ∀ t, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}) := by
  have hL : Kyprianou.Ch05.IsLeftLimitVersion P X (fun t w => Function.leftLim (fun r => X r w) t) := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t ht
    have hEx := (hw t).2.resolve_left (ne_of_gt ht)
    have hh := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun r => X r w) (a := t) (by simpa using hEx)
    unfold Function.leftLimWithin at hh
    rwa [show Iio t ∩ (univ : Set NNReal) = Iio t from inter_univ _] at hh
  refine ⟨hL,?_⟩
  filter_upwards [hL, hX.2.1, hX.2.2.2.2] with w hwL hzero hw
  refine ⟨hzero,hwL,?_⟩
  intro t
  have hLin (s : NNReal) : ∃ r : ℝ, Tendsto (fun u => X u w) (𝓝[Iio s] s) (𝓝 r) := by
    rcases (hw s).2 with (rfl | hs)
    · exact ⟨0,by simp⟩
    · exact hs
  obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
    (fun u => X u w) (fun s => (hw s).1.tendsto) hLin t
  exact ⟨b,by rintro _ ⟨r,hr,rfl⟩; exact hb ⟨⟨r,⟨zero_le,hr.le⟩⟩,rfl⟩⟩



private theorem actualAdmissibleBivariateLadderPotentialExistsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ U : Measure (NNReal × ℝ), ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := by
  let X' (t : NNReal) (w : NullMeasurableSpace Ω P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Ω P) := L t w
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨by rw [show Q univ = P univ from P.completion_apply univ]; exact measure_univ⟩
  letI : Q.IsComplete := Measure.completion.isComplete P
  let p : NullMeasurableSpace Ω P → Ω := fun w => w
  have hp : Measurable p := fun B hB => hB.nullMeasurableSet
  have hmp : Measure.map p Q = P := by
    ext B hB
    rw [Measure.map_apply hp hB]
    exact P.completion_apply B
  have hX' : IsRealLevyProcess Q X' := realLevyProcessPullsBackAlongMeasurePreservingV1 P Q p ⟨hp,hmp⟩ X hX
  have hM (t : NNReal) : Measurable (L' t) := by
    have hh : Measurable (L t) := (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
    intro A hA
    exact (hh hA).nullMeasurableSet
  have hMon : ∀ᵐ w ∂Q, Monotone (fun t => L' t w) := by
    apply ae_iff.mpr
    rw [show Q {w : NullMeasurableSpace Ω P | ¬ Monotone (fun t => L' t w)} =
      P {w : Ω | ¬ Monotone (fun t => L t w)} from P.completion_apply _]
    exact ae_iff.mp (hLocal.2.2.2.1.mono (fun w h => h.2.1))
  obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 Q X' L' hX' hM hMon
  refine ⟨U,?_⟩
  intro B hB
  rw [hU B hB]
  apply lintegral_congr
  intro s
  exact P.completion_apply _


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Uhat : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hUhat : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      Uhat B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1) :
    ∃ U : Measure (NNReal × ℝ),
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Lup s.toNNReal w
          t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∀ (At As : Set NNReal), MeasurableSet At → MeasurableSet As →
        ∀ x y : ℝ, 0 < x → 0 < y →
        let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
        let death : Ω → WithTop NNReal := fun _ => ⊤
        P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
          Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x ∧
          (t-lastMaximumContactBeforeUpcrossing X x w) ∈ At ∧
          lastMaximumContactBeforeUpcrossing X x w ∈ As} =
        ∫⁻ g in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
          Pi (Ioi (y+x-g+z.2)) ∂Uhat ∂V := by
  let Xleft (t : NNReal) (w : Ω) := Function.leftLim (fun r => X r w) t
  have hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft :=
    (canonicalLeftVersionAndPrefixBoundsOfRealLevyV1 P X hX).1
  let Ψ (theta : ℝ) : ℂ :=
    -(Complex.I * (↑(b*theta) : ℂ) -
      (↑(((sigma2 : ℝ)*theta^2)/(2:ℝ)) : ℂ) +
      ∫ z : ℝ, (Complex.exp (Complex.I * (↑(theta*z) : ℂ)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : ℂ) else 0) ∂Pi)
  have hΨ (t : NNReal) (theta : ℝ) :
      (∫ w, Complex.exp (Complex.I * (↑(theta*X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ) * Ψ theta) := by
    simpa only [Ψ,neg_mul_neg] using hTriplet.2.2.2 t theta
  obtain ⟨U,hU⟩ := actualAdmissibleBivariateLadderPotentialExistsV1 P X F Lup hX hUp
  refine ⟨U,hU,?_⟩
  intro At As ht hs x y hx hy
  exact timeNormalizedOriginalSelectedUpcrossingKernelV1
    P X Xleft F Lup Ldown b sigma2 Pi U Uhat Ψ hX hNC hTriplet hLeft hUp hDown
      hU hUhat hΨ hScale At As ht hs x y hx hy
