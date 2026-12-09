-- Prove2me | solution 1 for Noba2021.Bridges.runningSupAlongLeftSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:29.738675+00:00
-- url     : https://prove2.me/submissions/04379d8f-299a-488d-abbc-12c5132237a6

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (s : ℝ≥0) (T : ℕ → ℝ≥0)
    (hT : ∀ n, T n ≤ s) (hlim : Tendsto T atTop (𝓝 s))
    (hX : Tendsto (fun n => X (T n)) atTop (𝓝 (X s)))
    (hb : BddAbove (X '' Icc 0 s)) :
    Tendsto (fun n => LevyExtrema.SBA.runSup X (T n)) atTop (𝓝 (LevyExtrema.SBA.runSup X s)) := by
  let S (t : ℝ≥0) := sSup (X '' Icc 0 t)
  have hbn (t : ℝ≥0) (ht : t ≤ s) : BddAbove (X '' Icc 0 t) :=
    hb.mono (image_mono (Icc_subset_Icc_right ht))
  have hs0 (t : ℝ≥0) : (X '' Icc 0 t).Nonempty :=
    ⟨X 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  have he (t : ℝ≥0) : LevyExtrema.SBA.runSup X t = S t := rfl
  simp only [he]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have hex : ∃ t ∈ Icc (0:ℝ≥0) s, l < X t := by
      by_contra! h
      exact hl.not_ge (csSup_le (hs0 s) (by rintro _ ⟨t,ht,rfl⟩; exact h t ht))
    obtain ⟨t,ht,htx⟩ := hex
    rcases lt_or_eq_of_le ht.2 with hts | hts
    · filter_upwards [hlim.eventually (lt_mem_nhds hts)] with n hn
      exact htx.trans_le (le_csSup (hbn _ (hT n)) ⟨t,⟨ht.1,hn.le⟩,rfl⟩)
    · subst t
      filter_upwards [hX.eventually (lt_mem_nhds htx)] with n hn
      exact hn.trans_le (le_csSup (hbn _ (hT n)) ⟨T n,⟨bot_le,le_rfl⟩,rfl⟩)
  · intro u hu
    exact Eventually.of_forall (fun n => (csSup_le (hs0 _) (by
      rintro _ ⟨t,ht,rfl⟩
      exact le_csSup hb ⟨t,⟨ht.1,ht.2.trans (hT n)⟩,rfl⟩)).trans_lt hu)
