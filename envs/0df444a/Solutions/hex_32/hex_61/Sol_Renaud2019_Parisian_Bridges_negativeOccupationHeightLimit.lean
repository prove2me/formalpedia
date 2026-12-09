-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.negativeOccupationHeightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:30.487103+00:00
-- url     : https://prove2.me/submissions/64742584-cdef-4cbc-8d6b-c637af65a41e

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Lower positive heights increase negative occupation to the exact
strict-negative occupation at height zero. No assumption on time spent at
zero (in particular, no BV/UV split) is required. -/
theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (b : ℕ → ℝ) (hbm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hb0 : Tendsto b atTop (𝓝 0)) :
    let A (n : ℕ) := negativeOccupation (fun s ξ => b n+U s ξ) t ω
    Antitone (fun n => -(A n).toReal) ∧
      Tendsto (fun n => (A n).toReal) atTop (𝓝 (negativeOccupation U t ω).toReal) := by
  let E (n : ℕ) : Set ℝ := {s | 0 < s ∧ s ≤ (t : ℝ) ∧ b n+U s.toNNReal ω < 0}
  let C : Set ℝ := {s | 0 < s ∧ s ≤ (t : ℝ) ∧ U s.toNNReal ω < 0}
  have hMon : Monotone E := by
    intro n m hnm s hs
    refine ⟨hs.1,hs.2.1,?_⟩
    exact (add_le_add_left (hbm hnm) _).trans_lt hs.2.2
  have hU : (⋃ n, E n) = C := by
    ext s
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hs⟩
      exact ⟨hs.1,hs.2.1,(le_add_of_nonneg_left (hb n)).trans_lt hs.2.2⟩
    · intro hs
      have he : ∀ᶠ n in atTop, b n < - U s.toNNReal ω :=
        hb0.eventually (Iio_mem_nhds (neg_pos.mpr hs.2.2))
      obtain ⟨n,hn⟩ := he.exists
      exact ⟨n,hs.1,hs.2.1,(lt_neg_iff_add_neg.mp hn)⟩
  have hfin (B : Set ℝ) (hB : B ⊆ Ioc (0 : ℝ) (t : ℝ)) : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hB)
  have hfinE (n : ℕ) := hfin (E n) (fun _ hs => ⟨hs.1,hs.2.1⟩)
  have hfinC := hfin C (fun _ hs => ⟨hs.1,hs.2.1⟩)
  refine ⟨?_,?_⟩
  · intro n m hnm
    exact neg_le_neg ((ENNReal.toReal_le_toReal (hfinE n) (hfinE m)).mpr (measure_mono (hMon hnm)))
  · have hh := tendsto_measure_iUnion_atTop (μ := volume) hMon
    rw [hU] at hh
    exact (ENNReal.tendsto_toReal hfinC).comp hh
