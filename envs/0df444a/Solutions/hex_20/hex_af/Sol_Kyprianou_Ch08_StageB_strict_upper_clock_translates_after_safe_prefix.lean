-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_upper_clock_translates_after_safe_prefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:23:24.683664+00:00
-- url     : https://prove2.me/submissions/2f2712ca-070a-480e-8cde-be63e862c9fa

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (t : ℝ≥0) (c : ℝ) (hpre : ∀ s ≤ t, X s w ≤ c) :
    @Eq ℝ≥0∞ (tauPlus X c w)
      ((t : ℝ≥0∞) + (show ℝ≥0∞ from tauPlus (fun s (_ : Unit) => X (t + s) w) c ())) := by
  let A : Set ℝ≥0∞ := {u | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = u ∧ c < X s w}
  let B : Set ℝ≥0∞ := {u | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = u ∧ c < X (t + s) w}
  change sInf A = (t : ℝ≥0∞) + sInf B
  have hA : A = (fun u : ℝ≥0∞ => (t : ℝ≥0∞) + u) '' B := by
    ext u
    constructor
    · rintro ⟨s, _, rfl, hsX⟩
      have hts : t < s := lt_of_not_ge fun h => (not_lt_of_ge (hpre s h)) hsX
      have hs : t + (s - t) = s := add_tsub_cancel_of_le hts.le
      refine ⟨((s - t : ℝ≥0) : ℝ≥0∞), ⟨s - t, tsub_pos_of_lt hts, rfl, ?_⟩, ?_⟩
      · rwa [hs]
      · change (t : ℝ≥0∞) + ((s - t : ℝ≥0) : ℝ≥0∞) = (s : ℝ≥0∞)
        rw [← ENNReal.coe_add, hs]
    · rintro ⟨u, ⟨s, hs, rfl, hX⟩, rfl⟩
      exact ⟨t + s, (zero_le : 0 ≤ t).trans_lt (lt_add_of_pos_right _ hs) , ENNReal.coe_add t s, hX⟩
  rw [hA, ENNReal.add_sInf, sInf_image]
