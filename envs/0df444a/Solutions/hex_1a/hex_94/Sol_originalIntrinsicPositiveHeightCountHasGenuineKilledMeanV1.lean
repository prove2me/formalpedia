-- Prove2me | solution 1 for originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:47:01.805235+00:00
-- url     : https://prove2.me/submissions/3048ba81-67c6-48c1-a919-cce4442ae9d0

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_20.hex_78.Thm_genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
import Theorems.hex_b1.hex_cb.Thm_equalLawMonotoneRealPairHasCanonicalStoppedProductV1
import Theorems.hex_50.hex_1e.Thm_originalIntrinsicCountEqualsSameStoppedModelRawCountV1
import Theorems.hex_f9.hex_aa.Thm_canonicalRawStoppedPositiveHeightCountHasExactMeanV1
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
import Theorems.hex_9f.hex_c0.Thm_actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P.completion (fun (t : NNReal) (w : NullMeasurableSpace Ω P) => X t w))
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hZ : IsBivariateSubordinator Q Z) (hEm : Measurable E)
    (hEInd : IndepFun E (fun w t => Z t w) Q)
    (η dT dH : ℝ) (ν : Measure (ℝ × ℝ)) [SigmaFinite ν]
    (hSurv : ∀ s : NNReal, Q {w | (s:WithTop NNReal) < E w} =
      ENNReal.ofReal (Real.exp (-η*(s:ℝ))))
    (hTriplet : IsKilledBivariateSubordinator Q
      (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν)
    (hStat : ∀ s t : NNReal,
      Q.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
      Q.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) Q) :
    let D (w : NullMeasurableSpace Ω P) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : NullMeasurableSpace Ω P) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
    let νAsc := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    Measurable A → Measure.map A P.completion = Measure.map B Q →
    ∀ (At : Set NNReal) (Ah : Set ℝ),
      MeasurableSet At → MeasurableSet Ah → (∀ v ∈ Ah, 0 < v) →
      ∀ h : ℝ, 0 < h →
      (∫⁻ w, (∑' s : NNReal, if 0 < s ∧ s ≤ h.toNNReal then
        let t := inverseLocalTime L s w
        let tl := inverseLocalTimeLeft L s w
        if t ≠ ⊤ ∧ tl ≠ ⊤ ∧
          t.untopD 0 - tl.untopD 0 ∈ At ∧
          runningMaximum X (t.untopD 0) w - sSup {a : ℝ | ∃ r : NNReal, r < s ∧
            inverseLocalTime L r w ≠ ⊤ ∧
            a = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} ∈ Ah
        then (1:ENNReal) else 0 else 0) ∂P) =
      (∫⁻ s : ℝ in Ioc 0 h, ENNReal.ofReal (Real.exp (-η*s)) ∂volume) *
        νAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah} := by
  classical
  dsimp only
  intro hA hLaw
  let Ωc := NullMeasurableSpace Ω P
  let Xc (t : NNReal) (w : Ωc) := X t w
  let Lc (t : NNReal) (w : Ωc) := L t w
  have hM := realLevyRunningMaximumPathwiseControlsV1 P.completion Xc hX
  have hMax : ∀ᵐ w ∂P.completion, (∀ t, 0 ≤ runningMaximum X t w) ∧
      Monotone (fun t => runningMaximum X t w) := hM.mono (fun _ hw => ⟨hw.2.2.2.1,hw.2.2.2.2.1⟩)
  have hVA := hM.mono (fun w hw => actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
    Xc Lc w hw.2.2.2.2.1 hw.2.2.2.2.2)
  obtain ⟨Λ,mΛ,R,K,J,hR,hd⟩ :=
    ProbabilityTheory.exists_isPoissonPointFamily ((volume : Measure ℝ).prod ν)
  letI : MeasurableSpace Λ := mΛ
  letI : IsProbabilityMeasure R := hR
  let f (t : NNReal) (w : Γ) : ℝ := (Z t w).1
  let g (t : NNReal) (w : Γ) : ℝ := (Z t w).2
  let process (q : ℝ × ℝ → ℝ) (d : ℝ) (t : NNReal) (w : Λ) :=
    d*(t:ℝ) + (∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K J w)).toReal
  let cx := process Prod.fst dT
  let cy := process Prod.snd dH
  obtain ⟨hMeas,hPair,hRoot,hReg,hJump⟩ :=
    genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
      Q f g E η dT dH ν hTriplet hStat hInd R K J hd
  let μ := Q.map E
  obtain ⟨hμ,hBL,htail,hCL,hVL⟩ :=
    equalLawMonotoneRealPairHasCanonicalStoppedProductV1
      Q R Z cx cy E hEm hZ.1 (fun t => (hMeas t).1) (fun t => (hMeas t).2)
      hEInd hReg hPair
  letI : IsProbabilityMeasure μ := hμ
  let C (z : Λ × WithTop NNReal) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < z.2 then ((cx s z.1).toNNReal,(cy s z.1).toNNReal) else (⊤,⊤)
  have hCL' : Measure.map _ P.completion = Measure.map C (R.prod μ) := hLaw.trans hCL
  have hDistinct := positivePoissonDistinctActiveTimesV1GenericV1 R ν K J hd
  have hPos : ∀ᵐ w ∂ R, Monotone (fun s => cx s w) ∧ Monotone (fun s => cy s w) :=
    hReg.mono (fun _ hw => ⟨hw.1,hw.2.1⟩)
  have hLife (s : NNReal) := (htail s).trans (hSurv s)
  intro At Ah ht hh hAh h hh0
  have hEq := originalIntrinsicCountEqualsSameStoppedModelRawCountV1
    P (R.prod μ) X L C hBL.aemeasurable h.toNNReal At Ah ht hh hAh hMax hA hCL' hVA hVL
  have hCount := canonicalRawStoppedPositiveHeightCountHasExactMeanV1
    R ν K J hd μ cx cy hRoot hPos hDistinct hJump At Ah ht hh hAh h.toNNReal η hLife
  rw [Real.coe_toNNReal _ hh0.le] at hCount
  have hCombine := hEq.trans hCount
  have H := hTriplet
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,_,_⟩ := H
  let T := (fun s : NNReal => (s:ℝ)) '' At
  let M : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ p.2 ∈ Ah}
  have hmark : ν (T ×ˢ Ah) = (ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))) M := by
    have hJ : MeasurableSet M := (ht.preimage measurable_fst).inter (hh.preimage measurable_snd)
    have hm : Measurable (fun z : ℝ × ℝ => (z.1.toNNReal,z.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hm hJ]
    apply measure_congr
    have hCone : ∀ᵐ z ∂ν, z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ae_iff.mpr hs
    filter_upwards [hCone] with z hz
    have hT : z.1 ∈ T ↔ z.1.toNNReal ∈ At := by
      constructor
      · rintro ⟨u,hu,hu'⟩
        rw [← hu']
        simpa
      · intro h
        exact ⟨z.1.toNNReal,h,Real.coe_toNNReal _ hz.1⟩
    try apply propext
    change (z.1 ∈ T ∧ z.2 ∈ Ah) ↔ (z.1.toNNReal ∈ At ∧ z.2 ∈ Ah)
    exact hT.and Iff.rfl
  change _ = _ * (ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))) M
  rw [← hmark]
  first
  | exact hCombine
  | simpa only [and_assoc] using hCombine
