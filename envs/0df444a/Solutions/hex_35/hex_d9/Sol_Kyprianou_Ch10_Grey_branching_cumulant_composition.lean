-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_cumulant_composition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:15.128841+00:00
-- url     : https://prove2.me/submissions/89710959-318a-4983-8aa5-18419a610b1b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_c5.hex_77.Thm_Kyprianou_Ch10_Grey_population_conditional_laplace

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : Time → Time → Time)
    (hu : HasCumulant Y u) (s t θ : Time) :
    u (s+t) θ = u s (u t θ) := by
  let T : Mechanism.Parameters := ⟨0, 0, 0, 0, by simp, by simp⟩
  let v (r : ℝ) (q : Time) : ℝ := u r.toNNReal q
  have hV (r q : Time) : Real.toNNReal (v r q) = u r q := by simp [v]
  have hL (z r q : Time) : laplace Y z r q = expNegMass (v r q).toNNReal (z : Mass) := by
    rw [hV, hu]
  have h := population_conditional_laplace Y T hB hM v hL 1 s t θ univ MeasurableSet.univ
  rw [Measure.restrict_univ, hV] at h
  change laplace Y 1 (s+t) θ = laplace Y 1 s (u t θ) at h
  rw [hu, hu] at h
  have hi (a : Time) : expNegMass a ((1 : Time) : Mass) = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
    simp [expNegMass]
  simp only [hi] at h
  have hh := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hh
  exact NNReal.eq (neg_injective (Real.exp_injective hh))
