-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_ruin_clock_tendsto_of_uniform_lag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:44:35.949501+00:00
-- url     : https://prove2.me/submissions/5857c4f4-24fd-4f64-a11e-c1bb52e9f157

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology

theorem solution (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + e n) :
    let τ : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => U t) 0 ()
    let σ : ℕ → ℝ≥0∞ := fun n => (tauMinus (fun t (_ : Unit) => V n t) 0 () : ℝ≥0∞)
    (∀ n, τ ≤ σ n) ∧ Tendsto σ atTop (nhds (X := ℝ≥0∞) τ) := by
  intro τ σ
  have hlow (n : ℕ) : τ ≤ σ n := by
    refine le_sInf ?_
    rintro _ ⟨r, hr, rfl, hv⟩
    exact sInf_le ⟨r, hr, rfl, (hL n r).trans_lt hv⟩
  refine ⟨hlow, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (hlow n))
  · intro b hb
    let S : Set ℝ≥0∞ := {t | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = t ∧ U u < 0}
    have hS : τ = sInf S := rfl
    have hne : S.Nonempty := by
      by_contra h
      rw [hS, Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at hb
      exact not_top_lt hb
    have hsb : sInf S < b := by rw [← hS]; exact hb
    obtain ⟨_, ⟨r, hr, rfl, hUr⟩, hrb⟩ := exists_lt_of_csInf_lt hne hsb
    have hz : (0 : ℝ) < -U r := by linarith
    filter_upwards [he.eventually (Iio_mem_nhds hz)] with n hn
    have hV : V n r < 0 := (hU n r).trans_lt (by linarith [show e n < -U r from hn])
    exact (sInf_le (show (r : ℝ≥0∞) ∈ {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : ℝ≥0∞) = t ∧ V n u < 0} from ⟨r, hr, rfl, hV⟩)).trans_lt hrb
