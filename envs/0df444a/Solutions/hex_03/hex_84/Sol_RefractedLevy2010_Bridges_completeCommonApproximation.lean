-- Prove2me | solution 1 for RefractedLevy2010.Bridges.completeCommonApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:44.979423+00:00
-- url     : https://prove2.me/submissions/255dea3e-033c-4998-91ae-817f635558d2

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d3.hex_c1.Thm_RefractedLevy2010_Bridges_spectrallyNegativeMeasurePreservingPullback
import Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem solution {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {Fn : ℕ → Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (X : SpectrallyNegativeLevy P F) (Xn : ∀ n,SpectrallyNegativeLevy P (Fn n))
    (δ : ℝ) (hA : StrongApprox X Xn δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢) (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      𝒢.IsRightContinuous ∧ (∀ n,(𝒢n n).IsRightContinuous) ∧
      (∀ B : Set Ω',Q B=0 → MeasurableSet[𝒢 0] B) ∧
      (∀ n (B : Set Ω'),Q B=0 → MeasurableSet[𝒢n n 0] B) ∧
      ¬ Y.BoundedVariation ∧ X.ψ=Y.ψ ∧
      IdentDistrib (fun ω t=>X.X t ω) (fun ω t=>Y.X t ω) P Q ∧ StrongApprox Y Yn δ := by
  classical
  let Ω₁ := ULift.{u} Ω
  let R := P.map (ULift.up : Ω → Ω₁)
  let Ω' := NullMeasurableSpace Ω₁ R
  letI : MeasurableSpace Ω' := NullMeasurableSpace.instMeasurableSpace
  let Q : Measure Ω' := R.completion
  let j (ω : Ω') : Ω₁ := ω
  have hJ : MeasurePreserving j Q R := by
    have hj : Measurable j := fun _ hb => hb.nullMeasurableSet
    refine ⟨hj,?_⟩
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hj hB]
    rfl
  have hk : MeasurePreserving (ULift.down : Ω₁ → Ω) R P := by
    refine ⟨measurable_down,?_⟩
    rw [show R=P.map (ULift.up : Ω → Ω₁) from rfl,Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  let f := (ULift.down : Ω₁ → Ω) ∘ j
  have hf : MeasurePreserving f Q P := hk.comp hJ
  letI : Q.IsComplete := Measure.completion.isComplete R
  have hC (B : Set Ω') (h : Q B=0) : MeasurableSet B := measurableSet_of_null h
  obtain ⟨F',Y',hY',hc',hσ',hν'⟩ := Bridges.spectrallyNegativeMeasurePreservingPullback X f hf
  choose Fn' Yn' hYn' hcn' hσn' hνn' using fun n =>
    Bridges.spectrallyNegativeMeasurePreservingPullback (Xn n) f hf
  obtain ⟨𝒢,h𝒢,Y,_,hN,hY,hσ,hν,hψ,_⟩ := Bridges.completeRightFiltration Y' hC
  choose 𝒢n h𝒢n Yn _ hNn hYn hσn hνn hψn hdn using fun n =>
    Bridges.completeRightFiltration (Yn' n) hC
  have hΨ : X.ψ=Y.ψ := by
    rw [hψ]
    unfold SpectrallyNegativeLevy.ψ
    rw [hc',hσ',hν']
  have hBV : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσ,hσ',hν,hν']
  have hBVn (n : ℕ) : (Yn n).BoundedVariation ↔ (Xn n).BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσn,hσn',hνn,hνn']
  have hDn (n : ℕ) : (Yn n).drift=(Xn n).drift := by
    rw [hdn]
    unfold SpectrallyNegativeLevy.drift
    rw [hcn',hνn']
  have hW (ω : Ω') (t : ℝ≥0) : Y.X t ω=X.X t (f ω) := by rw [hY,hY']
  have hWn (n : ℕ) (ω : Ω') (t : ℝ≥0) : (Yn n).X t ω=(Xn n).X t (f ω) := by rw [hYn,hYn']
  refine ⟨Ω',inferInstance,Q,𝒢,𝒢n,Y,Yn,h𝒢,h𝒢n,hN,hNn,fun hb => hUBV (hBV.mp hb),hΨ,?_,?_,?_,?_⟩
  · let g (ω : Ω) (t : ℝ≥0) := X.X t ω
    have hg : Measurable g := measurable_pi_lambda _ fun t => (X.adapted t).mono (F.le t) le_rfl
    have he : (fun ω t=>Y.X t ω) = g ∘ f := funext fun ω => funext fun t => hW ω t
    rw [he]
    exact ⟨hg.aemeasurable,(hg.comp hf.measurable).aemeasurable,
      by rw [← Measure.map_map hg hf.measurable,hf.map_eq]⟩
  · intro n
    obtain ⟨hb,hs⟩ := hA.1 n
    exact ⟨(hBVn n).mpr hb,hs.1,fun hy => (hDn n).symm ▸ hs.2 ((hBVn n).mp hy)⟩
  · intro T
    filter_upwards [hf.quasiMeasurePreserving.ae (hA.2.1 T)] with ω hω e he
    obtain ⟨N,hN'⟩ := hω e he
    refine ⟨N,fun n hn t ht => ?_⟩
    rw [hWn,hW]
    exact hN' n hn t ht
  · intro _
    simp_rw [hDn]
    exact hA.2.2 hUBV
