-- Prove2me | solution 1 for actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:33:37.456169+00:00
-- url     : https://prove2.me/submissions/78e3815b-5fd9-42b4-ab47-6c25eed11762

import Mathlib
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_63.hex_eb.Thm_actualMarkedInverseLadderKernelAnalyticDataV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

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


private theorem actualMarkedInverseLadderBivariateExponentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑(tau.untopD 0 : NNReal) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑r : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  classical
  let Y (r : Real) (w : Omega) :=
    ((inverseLocalTime L r.toNNReal w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
  let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
  let μ (r : Real) := Measure.map (Y (max r 0)) (P.restrict (S (max r 0)))
  let G (p : ℂ × ℂ) (r : Real) :=
    ∫ y, Complex.exp (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ r
  obtain ⟨hY,hS,h0,hK,hConv⟩ := actualMarkedInverseLadderKernelAnalyticDataV1 P X L hX hirr hMarked
  obtain ⟨hF,hMass,hZero,hTime,hSem,hFormula⟩ :=
    survivingBivariateLawKernelAnalyticInputsV1 P Y S hY hS h0 hConv
  obtain ⟨k,hExp,hCont,hDiff⟩ := bivariateLaplaceSubprobabilitySemigroupExponentV1
    μ hF hMass hZero G (fun _ _ => rfl) hTime (fun p _ _ => hSem p)
  refine ⟨k,?_,hCont,hDiff⟩
  intro a b ha hb r
  have hex := hExp (a,b) ha hb (r : Real) r.2
  have hf := hFormula (a,b) (r : Real) r.2
  change G (a,b) (r : Real) = ∫ w, (S (r : Real)).indicator
    (fun w => Complex.exp (-(a * (↑((Y (r : Real) w).1 : ℝ) : ℂ) +
      b * (↑((Y (r : Real) w).2 : ℝ) : ℂ)))) w ∂P at hf
  rw [hf] at hex
  rw [← hex]
  apply integral_congr_ae
  filter_upwards [hX.2.1,hX.2.2.2.2] with w hw hPath
  let tau := inverseLocalTime L r w
  have hN : (r : Real).toNNReal = r := by simp
  by_cases ht : tau = ⊤
  · have hmem : w ∉ S (r : Real) := by
      change ¬ (inverseLocalTime L (r : Real).toNNReal w ≠ ⊤)
      rw [hN]
      exact not_not_intro ht
    rw [indicator_of_notMem hmem]
    change (if tau = ⊤ then _ else _) = 0
    rw [if_pos ht]
  · have hmem : w ∈ S (r : Real) := by
      change inverseLocalTime L (r : Real).toNNReal w ≠ ⊤
      rw [hN]
      exact ht
    rw [indicator_of_mem hmem]
    have hBound (u : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 u) := by
      obtain ⟨v,hv⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun t => X t w) (fun t => (hPath t).1) (fun t => by
          rcases (hPath t).2 with h | h
          · subst t; exact ⟨X 0 w,by simp⟩
          · exact h) u
      exact ⟨v,fun y ⟨t,ht',hy⟩ => hy ▸ hv ⟨⟨t,ht'⟩,rfl⟩⟩
    have hNonneg (u : NNReal) : 0 ≤ runningMaximum X u w := by
      rw [← hw]
      exact le_csSup (hBound u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hn : inverseLocalTime L r w ≠ ⊤ := ht
    simp only [hn,if_false,Y,hN,Real.coe_toNNReal _ (hNonneg _)]


theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑(tau.untopD 0 : NNReal) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑r : ℂ) * k a b)) ∧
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
  have hi' : IsIrregularFor P.completion X' 0 (Ici 0) := hirr
  have hm' : IsIndependentlyMarkedMaximumClock P.completion X' L' := by
    obtain ⟨a,ha,M,hM,hTail,hIID,hInd,hPath⟩ := hMarked
    exact ⟨a,ha,fun i w => M i w,fun i B hB => (hM i hB).nullMeasurableSet,
      hTail,hIID,hInd,hPath⟩
  obtain ⟨k,hExp,hCont,hDiff⟩ :=
    actualMarkedInverseLadderBivariateExponentV1 P.completion X' L' hX' hi' hm'
  obtain ⟨hY,hS,_,_,_⟩ := actualMarkedInverseLadderKernelAnalyticDataV1 P.completion X' L' hX' hi' hm'
  refine ⟨k,?_,hCont,hDiff⟩
  intro a b ha hb r
  let τ (w : Omega) := inverseLocalTime L r w
  let f (w : Omega) : ℂ := if τ w = ⊤ then 0 else Complex.exp (-
    (a * (↑((τ w).untopD 0 : NNReal) : ℂ) +
      b * (↑(runningMaximum X ((τ w).untopD 0) w) : ℂ)))
  let g (w : Omega) : ℂ := if τ w = ⊤ then 0 else Complex.exp (-
    (a * (↑((τ w).untopD 0 : NNReal) : ℂ) +
      b * (↑((runningMaximum X ((τ w).untopD 0) w).toNNReal : NNReal) : ℂ)))
  have hG : Measurable (fun w : NullMeasurableSpace Omega P => g w) := by
    have h := hY (r : Real)
    have hn : (r : Real).toNNReal = r := by simp
    change Measurable (fun w : NullMeasurableSpace Omega P =>
      ((inverseLocalTime L' (r : Real).toNNReal w).untopD 0,
      (runningMaximum X' ((inverseLocalTime L' (r : Real).toNNReal w).untopD 0) w).toNNReal)) at h
    rw [hn] at h
    have hs := hS (r : Real)
    change MeasurableSet {w : NullMeasurableSpace Omega P |
      inverseLocalTime L' (r : Real).toNNReal w ≠ ⊤} at hs
    rw [hn] at hs
    have hs' : MeasurableSet {w : NullMeasurableSpace Omega P | τ w = ⊤} := by
      have he : {w : NullMeasurableSpace Omega P | τ w = ⊤} =
          {w : NullMeasurableSpace Omega P | inverseLocalTime L' r w ≠ ⊤}ᶜ := by
        ext w
        simp [τ,L'] <;> rfl
      rw [he]
      exact hs.compl
    refine Measurable.ite hs' measurable_const (Measurable.cexp ?_)
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp h.fst))).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp h.snd)))).neg
  have hfg : f =ᵐ[P] g := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hw hPath
    have hBound (u : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 u) := by
      obtain ⟨v,hv⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun t => X t w) (fun t => (hPath t).1) (fun t => by
          rcases (hPath t).2 with h | h
          · subst t; exact ⟨X 0 w,by simp⟩
          · exact h) u
      exact ⟨v,fun y ⟨t,ht,hy⟩ => hy ▸ hv ⟨⟨t,ht⟩,rfl⟩⟩
    have hNonneg (u : NNReal) : 0 ≤ runningMaximum X u w := by
      rw [← hw]
      exact le_csSup (hBound u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    simp only [f,g,Real.coe_toNNReal _ (hNonneg _)]
  have hf : AEStronglyMeasurable f P :=
    ((show NullMeasurable g P from fun B hB => hG hB).aemeasurable.aestronglyMeasurable).congr hfg.symm
  have htrans : (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    let hle : (inferInstance : MeasurableSpace Omega) ≤
        (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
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
  exact hExp a b ha hb r
