-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.dominates_iff_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:06:03.316772+00:00
-- url     : https://prove2.me/submissions/a5a9728f-fa68-4533-aedc-8de80a3a0f59

import Mathlib
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) :
    Dominates G r q ↔ (∀ e, 0 ≤ q e) ∧ ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, q e := by
  constructor
  · rintro ⟨hq0, x, hx, hxq⟩
    obtain ⟨-, -, -, -, hcut⟩ := arborescence_polytope_valid G r x hx
    exact ⟨hq0, fun S hS => (hcut S hS).trans (Finset.sum_le_sum (fun e _ => hxq e))⟩
  · rintro ⟨hq0, hcut⟩
    obtain ⟨x, hx, hxq⟩ := edmonds_dominated_point_real G r q hq0 1 one_pos hcut
    exact ⟨hq0, x, hx, fun e => by simpa using hxq e⟩
