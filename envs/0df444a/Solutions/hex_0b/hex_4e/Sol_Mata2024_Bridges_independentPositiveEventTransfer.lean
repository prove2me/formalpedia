-- Prove2me | solution 1 for Mata2024.Bridges.independentPositiveEventTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:35.78621+00:00
-- url     : https://prove2.me/submissions/3a1d06fd-e831-4129-8d1b-800631ae0b7f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) (X : Ω→U) (T : Ω→V) (hX : Measurable X) (hT : Measurable T)
    (hI : IndepFun T X P) (G : Set U) (C : Set V)
    (hG : MeasurableSet G) (hC : MeasurableSet C) (hPos : 0 < P (T ⁻¹' C))
    (h : ∀ᵐ ω ∂P, T ω ∈ C → X ω ∈ G) :
    ∀ᵐ u ∂P.map X, u ∈ G := by
  have H := hI.measure_inter_preimage_eq_mul C Gᶜ hC hG.compl
  have hZero : P ((T ⁻¹' C) ∩ (X ⁻¹' Gᶜ)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with ω ho hω
    exact hω.2 (ho hω.1)
  have he : P (X ⁻¹' Gᶜ) = 0 := (mul_eq_zero.mp (H.symm.trans hZero)).resolve_left hPos.ne'
  have hNull : (P.map X) Gᶜ = 0 := by rw [Measure.map_apply hX hG.compl,he]
  exact (measure_eq_zero_iff_ae_notMem.mp hNull).mono (fun _ hw => by simpa only [mem_compl_iff,not_not] using hw)
