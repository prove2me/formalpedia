-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.canonical_real_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:53:02.177697+00:00
-- url     : https://prove2.me/submissions/d3903659-bc90-40a0-b15c-8634372f656f

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (Z : Type) (mZ : MeasurableSpace Z),
      letI : MeasurableSpace Z := mZ
      ∃ (κ : Ω → Z) (_ : Measurable κ) (G : Filtration ℝ≥0 mZ)
        (Y : SpectrallyNegativeLevy (P.map κ) G),
        (∀ t w, Y.X t (κ w) = X.X t w) ∧
        Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν := by
  let trace (w : Ω) : ℝ≥0 → ℝ := fun t => X.X t w
  let Z := Set.range trace
  let κ (w : Ω) : Z := ⟨trace w, ⟨w,rfl⟩⟩
  let Y (t : ℝ≥0) (p : Z) := p.val t
  have htrace : Measurable trace := measurable_pi_lambda _ fun t => (X.adapted t).mono (𝓕.le t) le_rfl
  have hκ : Measurable κ := htrace.subtype_mk
  have hY (t : ℝ≥0) : Measurable (Y t) := (measurable_pi_apply t).comp measurable_subtype_coe
  let G := Filtration.natural Y (fun t => (hY t).stronglyMeasurable)
  letI : IsProbabilityMeasure P := X.isProbability
  letI : IsProbabilityMeasure (P.map κ) := Measure.isProbabilityMeasure_map hκ.aemeasurable
  have hPull (s : ℝ≥0) {A : Set Z} (hA : MeasurableSet[G s] A) :
      MeasurableSet[𝓕 s] (κ ⁻¹' A) := by
    change MeasurableSet[Filtration.natural Y _ s] A at hA
    rw [Filtration.natural_eq_comap] at hA
    obtain ⟨B,hB,rfl⟩ := hA
    change MeasurableSet[𝓕 s] ((fun w (t : Iic s) => X.X t w) ⁻¹' B)
    have had (t : Iic s) : Measurable[𝓕 s] (X.X t.val) :=
      (X.adapted t.val).mono (𝓕.mono t.property) le_rfl
    letI : MeasurableSpace Ω := 𝓕 s
    exact (measurable_pi_lambda _ had) hB
  have hIn (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun p => Y t p - Y s p) inferInstance) (G s) (P.map κ) := by
    apply (indep_iff_forall_indepSet (P.map κ)).2
    intro A B hA hB
    have hMA : MeasurableSet A := by
      obtain ⟨K,hK,rfl⟩ := hA
      exact ((hY t).sub (hY s)) hK
    have hMB : MeasurableSet B := G.le s _ hB
    have hAp : MeasurableSet[MeasurableSpace.comap (fun w => X.X t w - X.X s w) inferInstance]
        (κ ⁻¹' A) := by
      obtain ⟨K,hK,rfl⟩ := hA
      exact ⟨K,hK,rfl⟩
    have H := (X.indepIncrements s t hst).indepSet_of_measurableSet hAp (hPull s hB)
    apply (indepSet_iff_measure_inter_eq_mul hMA hMB (P.map κ)).2
    rw [Measure.map_apply hκ (hMA.inter hMB), Measure.map_apply hκ hMA, Measure.map_apply hκ hMB]
    exact H.measure_inter_eq_mul
  have hStat (s t : ℝ≥0) (hst : s ≤ t) :
      IdentDistrib (fun p => Y t p - Y s p) (Y (t-s)) (P.map κ) (P.map κ) := by
    have hm : Measurable (fun p : Z => Y t p - Y s p) := (hY t).sub (hY s)
    refine ⟨hm.aemeasurable,(hY _).aemeasurable,?_⟩
    rw [Measure.map_map hm hκ, Measure.map_map (hY _) hκ]
    exact (X.stationaryIncrements s t hst).map_eq
  have hLap (t : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ) :
      Integrable (fun p => Real.exp (θ * Y t p)) (P.map κ) ∧
        ∫ p, Real.exp (θ * Y t p) ∂(P.map κ) = Real.exp ((t : ℝ) * laplaceExponent X.c X.σ X.ν θ) := by
    have hm : Measurable (fun p => Real.exp (θ * Y t p)) :=
      Real.continuous_exp.measurable.comp ((hY t).const_mul θ)
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable hκ.aemeasurable).2 (X.laplace t θ hθ).1,?_⟩
    rw [integral_map hκ.aemeasurable hm.aestronglyMeasurable]
    exact (X.laplace t θ hθ).2
  let L : SpectrallyNegativeLevy (P.map κ) G :=
    { X := Y
      c := X.c
      σ := X.σ
      ν := X.ν
      isProbability := Measure.isProbabilityMeasure_map hκ.aemeasurable
      σ_nonneg := X.σ_nonneg
      ν_Ici := X.ν_Ici
      ν_integrable := X.ν_integrable
      X_zero := fun ⟨_,w,rfl⟩ => X.X_zero w
      rightCont := fun ⟨_,w,rfl⟩ t => X.rightCont w t
      leftLim := fun ⟨_,w,rfl⟩ t ht => X.leftLim w t ht
      noPosJumps := fun ⟨_,w,rfl⟩ t l ht h => X.noPosJumps w t l ht h
      adapted := by
        intro t
        exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun i (_ : i ≤ t) =>
          MeasurableSpace.comap (Y i) inferInstance) t le_rfl)
      indepIncrements := hIn
      stationaryIncrements := hStat
      laplace := hLap }
  exact ⟨Z,inferInstance,κ,hκ,G,L,fun _ _ => rfl,rfl,rfl,rfl⟩
