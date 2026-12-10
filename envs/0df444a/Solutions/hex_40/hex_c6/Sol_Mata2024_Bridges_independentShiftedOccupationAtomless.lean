-- Prove2me | solution 1 for Mata2024.Bridges.independentShiftedOccupationAtomless
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:48:04.839614+00:00
-- url     : https://prove2.me/submissions/5a8ecf2d-007a-4161-8d97-87ed6d9b0e0b

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory
set_option autoImplicit false

theorem solution {Ω U T : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [SFinite μ]
    (A : Ω→ℝ) (Y : Ω→U) (hmA : Measurable A) (hmY : Measurable Y) (hInd : A ⟂ᵢ[P] Y)
    (G : U×T→ℝ) (hmG : Measurable G)
    (hG : ∀ a : ℝ, ((P.map Y).prod μ) {z | G z = a} = 0) (a : ℝ) :
    ∀ᵐ z ∂P.prod μ, A z.1-G (Y z.1,z.2) ≠ a := by
  let ν := P.map Y
  let κ := P.map A
  let X (z : Ω×T) := (A z.1,Y z.1,z.2)
  let C : Set (ℝ×U×T) := {z | z.1-G z.2=a}
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmY.aemeasurable
  have hmC : MeasurableSet C := measurableSet_eq_fun
    (measurable_fst.sub (hmG.comp measurable_snd)) measurable_const
  have hM : Measurable X :=
    (hmA.comp measurable_fst).prodMk ((hmY.comp measurable_fst).prodMk measurable_snd)
  have he : (P.prod μ).map X = κ.prod (ν.prod μ) := by
    let H (ω : Ω) := (A ω,Y ω)
    have hH : Measurable H := hmA.prodMk hmY
    have H₀ : P.map H = κ.prod ν := hInd.map_prod_eq_prod_map_map hmA.aemeasurable hmY.aemeasurable
    have hX : X = MeasurableEquiv.prodAssoc ∘ Prod.map H id := rfl
    rw [hX,← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hH.prodMap measurable_id),
      ← Measure.map_prod_map P μ hH measurable_id,Measure.map_id,H₀,(measurePreserving_prodAssoc κ ν μ).map_eq]
  have hZ : (κ.prod (ν.prod μ)) C = 0 := by
    rw [Measure.prod_apply hmC]
    have h (x : ℝ) : (ν.prod μ) (Prod.mk x ⁻¹' C) = 0 := by
      have H : Prod.mk x ⁻¹' C = {z | G z = x-a} := by
        ext z
        simp [C]
        constructor <;> intro H <;> linarith
      rw [H]
      exact hG _
    simp [h]
  have hN : ∀ᵐ z ∂(P.prod μ).map X, z ∉ C := by
    rw [he]
    exact (measure_eq_zero_iff_ae_notMem (μ:=κ.prod (ν.prod μ)) (s:=C)).mp hZ
  exact (ae_map_iff hM.aemeasurable hmC.compl).mp hN
