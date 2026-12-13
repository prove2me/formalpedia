-- Prove2me | solution 1 for RefractedLevy2010.Bridges.canonicalFullPathDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:36.88515+00:00
-- url     : https://prove2.me/submissions/c1bfeebe-6adc-48ac-93c3-876e0f49ca67

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (S : Set (ℝ≥0 → ℝ)) (hX : ∀ ω, (fun t => X.X t ω) ∈ S)
    (h0 : ∀ z ∈ S, z 0 = 0)
    (hR : ∀ z ∈ S, ∀ t, ContinuousWithinAt z (Ici t) t)
    (hL : ∀ z ∈ S, ∀ t > 0, ∃ l, Tendsto z (𝓝[<] t) (𝓝 l))
    (hJ : ∀ z ∈ S, ∀ t l, 0 < t → Tendsto z (𝓝[<] t) (𝓝 l) → z t ≤ l) :
    ∃ (Q : Measure S) (𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace S))
      (Y : SpectrallyNegativeLevy Q 𝓖),
      Y.ψ = X.ψ ∧ Y.drift = X.drift ∧ (Y.BoundedVariation ↔ X.BoundedVariation) ∧
      (∀ t z, Y.X t z = z.1 t) ∧
      ∃ J : Ω → S, Measurable J ∧ Q = P.map J ∧ (∀ t ω, Y.X t (J ω) = X.X t ω) := by
  classical
  let G : Ω → S := fun ω => ⟨fun t => X.X t ω,hX ω⟩
  let Z : ℝ≥0 → S → ℝ := fun t ω => ω.1 t
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hG : Measurable G :=
    (measurable_pi_lambda _ fun t => (X.adapted t).mono (𝓕.le t) le_rfl).subtype_mk
  let Q : Measure S := Measure.map G P
  let e (t : ℝ≥0) : MeasurableSpace S := MeasurableSpace.comap (Z t) inferInstance
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    ⟨fun t => ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), e s,
      fun _ _ h => iSup_le fun s => iSup_le fun hs =>
        le_iSup_of_le s (le_iSup_of_le (hs.trans h) le_rfl),
      fun _ => iSup_le fun s => iSup_le fun _ => (hZ s).comap_le⟩
  have hcomp (s : ℝ≥0) : MeasurableSpace.comap G (𝓖 s) ≤ 𝓕 s := by
    change MeasurableSpace.comap G (⨆ u : ℝ≥0, ⨆ (_ : u ≤ s), e u) ≤ _
    simp only [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro u
    apply iSup_le
    intro hu
    change MeasurableSpace.comap G (MeasurableSpace.comap (Z u) inferInstance) ≤ 𝓕 s
    rw [MeasurableSpace.comap_comp]
    exact ((X.adapted u).mono (𝓕.mono hu) le_rfl).comap_le
  have hcopy {s : Set S} (hs : MeasurableSet s) : Q s = P (G ⁻¹' s) :=
    Measure.map_apply hG hs
  letI := X.isProbability
  have hProb : IsProbabilityMeasure Q := ⟨by rw [hcopy MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Y : SpectrallyNegativeLevy Q 𝓖 := {
    X := Z
    c := X.c
    σ := X.σ
    ν := X.ν
    isProbability := hProb
    σ_nonneg := X.σ_nonneg
    ν_Ici := X.ν_Ici
    ν_integrable := X.ν_integrable
    X_zero := fun p => h0 p.1 p.2
    rightCont := fun p => hR p.1 p.2
    leftLim := fun p => hL p.1 p.2
    noPosJumps := fun p => hJ p.1 p.2
    adapted := by
      intro t
      exact (comap_measurable (Z t)).mono (le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)) le_rfl
    indepIncrements := by
      intro s t hst
      let f : S → ℝ := fun ω => Z t ω - Z s ω
      have hmF : Measurable f := (hZ t).sub (hZ s)
      apply (Indep_iff _ _ _).2
      intro A B hA hB
      have hA' : MeasurableSet A := hmF.comap_le _ hA
      have hB' : MeasurableSet B := (𝓖.le s) _ hB
      rw [hcopy (hA'.inter hB'),hcopy hA',hcopy hB',preimage_inter]
      apply (Indep_iff _ _ _).1 (X.indepIncrements s t hst)
      · have hw := (comap_measurable G) hA
        rwa [MeasurableSpace.comap_comp] at hw
      · exact hcomp s _ ((comap_measurable G) hB)
    stationaryIncrements := by
      intro s t hst
      refine ⟨((hZ t).sub (hZ s)).aemeasurable, (hZ (t-s)).aemeasurable, ?_⟩
      change Measure.map (fun ω => Z t ω - Z s ω) (Measure.map G P) =
        Measure.map (Z (t-s)) (Measure.map G P)
      rw [Measure.map_map (show Measurable (fun ω => Z t ω - Z s ω) from (hZ t).sub (hZ s)) hG,Measure.map_map (hZ (t-s)) hG]
      exact (X.stationaryIncrements s t hst).map_eq
    laplace := by
      intro t θ hθ
      have H := X.laplace t θ hθ
      let f : S → ℝ := fun ω => Real.exp (θ * Z t ω)
      have hf : Measurable f := (measurable_const.mul (hZ t)).exp
      change Integrable f (Measure.map G P) ∧
        (∫ ω, f ω ∂(Measure.map G P)) = _
      refine ⟨(integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable).2 H.1,?_⟩
      rw [integral_map hG.aemeasurable hf.aestronglyMeasurable]
      exact H.2 }
  exact ⟨Q,𝓖,Y,rfl,rfl,Iff.rfl,fun _ _ => rfl,G,hG,rfl,fun _ _ => rfl⟩
