-- Prove2me | solution 1 for Mata2024.Bridges.drawdownCountableAvoidance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:21:45.698952+00:00
-- url     : https://prove2.me/submissions/c45ba847-fb74-481d-9e26-afe9e4f71acd

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (μ : Measure T) [SFinite μ]
    (D : Ω×T→ℝ) (hmD : Measurable D)
    (h : ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ᵐ t ∂μ,D (ω,t) ≠ a)
    (f : ℝ→ℝ) (hF : Monotone f) (b : ℝ) :
    ∀ᵐ z ∂P.prod μ, ContinuousAt f (b-D z) := by
  let B : Set ℝ := {x | ¬ ContinuousAt f x}
  have hB : B.Countable := hF.countable_not_continuousAt
  haveI : Countable B := hB.to_subtype
  have hE (a : B) : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, b-D (ω,t) ≠ (a:ℝ) := by
    filter_upwards [h (b-a)] with ω ho
    exact ho.mono (fun t ht he => ht (by linarith))
  have hAll := ae_all_iff.mpr hE
  have hmF : Measurable (fun z => b-D z) := measurable_const.sub hmD
  have hm : MeasurableSet {z | ContinuousAt f (b-D z)} :=
    (hB.measurableSet.compl.preimage hmF).congr (by ext z; simp [B])
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hAll] with ω ho
  filter_upwards [ae_all_iff.mpr ho] with t ht
  by_contra hf
  exact ht ⟨_,hf⟩ rfl
