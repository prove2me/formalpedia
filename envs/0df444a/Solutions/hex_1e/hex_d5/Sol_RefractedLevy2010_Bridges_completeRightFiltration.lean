-- Prove2me | solution 1 for RefractedLevy2010.Bridges.completeRightFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:51:07.835467+00:00
-- url     : https://prove2.me/submissions/ad6219f1-a7ce-478d-a977-5e38cd93802f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hC : ∀ A : Set Ω, P A = 0 → MeasurableSet A) :
    ∃ (𝓖 : Filtration ℝ≥0 mΩ) (_ : 𝓖.IsRightContinuous)
      (Y : SpectrallyNegativeLevy P 𝓖), 𝓕 ≤ 𝓖 ∧
      (∀ A : Set Ω, P A = 0 → MeasurableSet[𝓖 0] A) ∧
      Y.X = X.X ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.ψ = X.ψ ∧ Y.drift = X.drift := by
  letI : P.IsComplete := ⟨hC⟩
  let m (t : ℝ≥0) : MeasurableSpace Ω :=
    @eventuallyMeasurableSpace Ω (𝓕 t) (ae P) _
  let G : Filtration ℝ≥0 mΩ := {
    seq := m
    mono' := by
      intro s t hst A hA
      obtain ⟨B,hB,he⟩ := hA
      exact ⟨B,𝓕.mono hst _ hB,he⟩
    le' := by
      intro t A hA
      obtain ⟨B,hB,he⟩ := hA
      exact (show NullMeasurableSet A P from ⟨B,𝓕.le t _ hB,he⟩).measurable_of_complete }
  have hFG : 𝓕 ≤ G := fun t A hA => ⟨A,hA,Eventually.of_forall fun _ => rfl⟩
  have hGnull (t : ℝ≥0) (A : Set Ω) (h : P A = 0) : MeasurableSet[G t] A := by
    have he : A =ᵐ[P] (∅ : Set Ω) := ae_eq_empty.mpr h
    exact ⟨∅,@MeasurableSet.empty Ω (𝓕 t),he⟩
  let Y₀ : SpectrallyNegativeLevy P G := {
    X with
    adapted := fun t => (X.adapted t).mono (hFG t) le_rfl
    indepIncrements := by
      intro s t hst
      apply (Indep_iff _ _ _).2
      intro A B hA hB
      obtain ⟨B',hB',he⟩ := hB
      rw [measure_congr he]
      have hi : (A ∩ B : Set Ω) =ᵐ[P] (A ∩ B' : Set Ω) := he.mono (fun ω hw => by
        change (ω ∈ A ∧ ω ∈ B) = (ω ∈ A ∧ ω ∈ B')
        exact congrArg (fun Q : Prop => A ω ∧ Q) hw)
      rw [measure_congr hi]
      exact (Indep_iff _ _ _).1 (X.indepIncrements s t hst) _ _ hA hB' }
  let Y : SpectrallyNegativeLevy P G.rightCont := {
    Y₀ with
    adapted := fun t => (Y₀.adapted t).mono (G.le_rightCont t) le_rfl
    indepIncrements := fun s t h => levy_indepIncrements_rightCont Y₀ s t h }
  refine ⟨G.rightCont,inferInstance,Y,hFG.trans G.le_rightCont,?_⟩
  exact ⟨fun A hA => G.le_rightCont 0 _ (hGnull 0 A hA),rfl,rfl,rfl,rfl,rfl⟩
