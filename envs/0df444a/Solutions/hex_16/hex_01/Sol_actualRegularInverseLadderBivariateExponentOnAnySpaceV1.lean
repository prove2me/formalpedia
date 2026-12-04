-- Prove2me | solution 1 for actualRegularInverseLadderBivariateExponentOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:04:09.612276+00:00
-- url     : https://prove2.me/submissions/7a9159ec-3a0a-4b7e-b098-14986a2ef1e4

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA
private theorem actualRegularInverseLadderBivariateExponentOnAnySpaceFromClockComparisonV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComparison : ∀
      (G : NNReal → MeasurableSpace (NullMeasurableSpace Omega P))
      (L₀ : NNReal → NullMeasurableSpace Omega P → NNReal),
      IsAdmissibleLocalTimeAtMaximum P.completion G
        (fun t (w : NullMeasurableSpace Omega P) => X t w) L₀ →
      (∀ᵐ w ∂P.completion, Continuous (fun t => L₀ t w) ∧ L₀ 0 w = 0) →
      ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P.completion, ∀ t, L t w = c * L₀ t w) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  classical
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hRegular' : IsRegularFor P.completion X' 0 (Ici 0) := hRegular
  obtain ⟨G,L₀,k,hG,hL₀,hCont₀,hExp,hCont,hDiff⟩ :=
    canonicalRegularInverseLadderBivariateExponentV1 P.completion X' hX' hRegular'
  obtain ⟨c,hc,hScale⟩ := hComparison (fun t => G t) L₀ hL₀ hCont₀
  have hex (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let τ := inverseLocalTime L₀ r w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X' (τ.untopD 0) w):ℂ)) ∂P.completion) =
      Complex.exp (-(↑(r:ℝ):ℂ) * k a b) := by
    simpa only [neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hExp a b ha hb r
  obtain ⟨hScaled,hCT,_⟩ := actualLadderExponentTransportUnderClockScaleV1
    P.completion X' L₀ L' c hc hScale k hex hCont (fun a ha => hDiff a ha.le)
  let j (a b : ℂ) := k a b / (↑(c:ℝ):ℂ)
  obtain ⟨hF,_,hLmLocal,hShape,_,_,_,_⟩ := hL
  have hLm' (t : NNReal) : Measurable (L' t) := ((hLmLocal t).mono (hF.2 t) le_rfl).comp hpi
  have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := by
    have h : ∀ᵐ w ∂P, Monotone (fun r => L r w) := hShape.mono (fun w hw => hw.2.1)
    exact h
  obtain ⟨I,H,K,hI,hH,hK,hAE,_,_⟩ :=
    actualBivariateLadderKernelMeasurableV1 P.completion X' L' hX' hLm' hMono'
  refine ⟨j,?_,hCT,fun a ha => (hDiff a ha).div_const _⟩
  intro a b ha hb r
  let f (w : Omega) : ℂ := let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Complex.exp
        (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ)))
  let g (w : NullMeasurableSpace Omega P) : ℂ :=
    if I ((r : ℝ),w) = ⊤ then 0 else Complex.exp
      (-(a * (↑(H ((r : ℝ),w)).1 : ℂ) + b * (↑(H ((r : ℝ),w)).2 : ℂ)))
  have hg : Measurable g := by
    have hp : Measurable (fun w : NullMeasurableSpace Omega P => ((r : ℝ),w)) :=
      measurable_const.prodMk measurable_id
    have hH' := hH.comp hp
    refine Measurable.ite ((hI.comp hp) (measurableSet_singleton ⊤)) measurable_const (Measurable.cexp ?_)
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.fst)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.snd))).neg
  have hfg : f =ᵐ[P] fun w => g w := by
    have hAE' : ∀ᵐ w ∂P, ∀ s : ℝ,
        I (s,w) = inverseLocalTime L s.toNNReal w ∧
        H (s,w) = ((((inverseLocalTime L s.toNNReal w).untopD 0 : NNReal) : ℝ),
          runningMaximum X ((inverseLocalTime L s.toNNReal w).untopD 0) w) := hAE
    filter_upwards [hAE'] with w hw
    obtain ⟨hi,hh⟩ := hw (r : ℝ)
    have he : (r : ℝ).toNNReal = r := by simp
    rw [he] at hi hh
    simp only [f,g,hi,hh]
  have hf : AEStronglyMeasurable f P :=
    ((show NullMeasurable (fun w : Omega => g w) P from fun _ hs => hg hs).aemeasurable.aestronglyMeasurable).congr hfg.symm
  have htrans : (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
      fun _ hs => hs.nullMeasurableSet
    have htrim : P.completion.trim hle = P := by
      apply @Measure.ext Omega m
      intro B hB
      exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
    have hf' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr hf
    exact (integral_trim_ae hle hf').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  change (∫ w, f w ∂P) = _
  rw [← htrans]
  change (∫ w : NullMeasurableSpace Omega P, let t := inverseLocalTime L' r w
    if t = ⊤ then 0 else Complex.exp
      (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum X' (t.untopD 0) w) : ℂ))) ∂P.completion) = _
  simpa only [j,neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hScaled a b ha hb r



theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  apply actualRegularInverseLadderBivariateExponentOnAnySpaceFromClockComparisonV1 P F X L hX hRegular hL
  intro G L₀ hL₀ hCont₀
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  let F' (t : NNReal) : MeasurableSpace (NullMeasurableSpace Omega P) := F t
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hL' : IsAdmissibleLocalTimeAtMaximum P.completion F' X' L' :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
  have hRegular' : IsRegularFor P.completion X' 0 (Ici 0) := hRegular
  exact continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    P.completion G F' X' L₀ L' hX' hL₀ hL' hCont₀ (hL'.2.2.2.2.2.2.1 hRegular')
