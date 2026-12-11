-- Prove2me | solution 1 for Cycbp.exists_foldWalk_of_odd_walk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:34:34.283343+00:00
-- url     : https://prove2.me/submissions/4d633c33-714e-4698-93f2-5eab5b6e0d6d

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_34.hex_2f.Thm_Cycbp_MinOddWalk_rep_odd
import Theorems.hex_40.hex_59.Thm_Cycbp_MinOddWalk_rep_sum
import Theorems.hex_76.hex_7a.Thm_Cycbp_FoldWalk_card_arms
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem FoldWalk.rev {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) :
    FoldWalk G (fun t => u (L - t)) L (L - 1 - c) := by
  refine ⟨fun t ht => ?_, fun p q hpq hq heq => ?_⟩
  · have := (h.walk (L - (t + 1)) (by omega)).symm
    rwa [show L - (t + 1) + 1 = L - t by omega] at this
  · have := h.sym (L - q) (L - p) (by omega) (by omega) heq.symm
    omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

/-- A shortest odd walk from `x` to `y` exists as soon as some odd walk does. -/
theorem exists_minOddWalk_of_walk {V : Type u} {G : SimpleGraph V} {x y : V} (w : G.Walk x y)
    (hw : Odd w.length) : ∃ (L : ℕ) (u : ℕ → V), MinOddWalk G x y L u := by
  classical
  have hex : ∃ n, ∃ u : ℕ → V, Odd n ∧ WalkFn G n u ∧ u 0 = x ∧ u n = y :=
    ⟨w.length, fun p => w.getVert p, hw, fun _ hp => w.adj_getVert_succ hp, w.getVert_zero,
      w.getVert_length⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, u, ⟨h1, h2, h3, h4, fun L' u' o w s t => Nat.find_min' hex ⟨u', o, w, s, t⟩⟩⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Claim 6.7/6.8 with the length bound.** Two distinct vertices `x, y` of a finite graph that
are joined by a walk with an odd number of edges are the ends `u 0 = x`, `u L = y` of a fold walk
(two-path structure) `FoldWalk G u L c` with `c < L`, `L` odd, and `L = 1` or `L + 5 ≤ 2|V|`. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V)
    (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ c < L ∧ Odd L ∧
      (L = 1 ∨ L + 5 ≤ 2 * Fintype.card V) ∧ u 0 = x ∧ u L = y := by
  obtain ⟨L, u, h⟩ := exists_minOddWalk_of_walk w hw
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  -- the fold shape, in one of the two directions
  obtain ⟨u', c, hf, hcL, hlc, hends⟩ : ∃ (u' : ℕ → V) (c : ℕ), FoldWalk G u' L c ∧ c < L ∧
      L ≤ 2 * c + 1 ∧ ((u' 0 = x ∧ u' L = y) ∨ (u' 0 = y ∧ u' L = x)) := by
    by_cases hr : ∃ p q, p < q ∧ q ≤ L ∧ u p = u q
    · obtain ⟨p0, q0, h0, hq0, he0⟩ := hr
      have hs : (q0 - p0) % 2 = 1 := Nat.odd_iff.mp (h.rep_odd h0 hq0 he0)
      rcases le_or_gt L (p0 + q0) with hsL | hsL
      · refine ⟨u, (p0 + q0 - 1) / 2, ⟨h.walk, fun p q hpq hq he => ?_⟩, by omega, by omega,
          Or.inl ⟨h.start, h.stop⟩⟩
        have := h.rep_sum hpq hq he h0 hq0 he0
        omega
      · refine ⟨fun t => u (L - t), (2 * L - (p0 + q0) - 1) / 2, ⟨fun t ht => ?_,
          fun p q hpq hq he => ?_⟩, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
        · have := (h.walk (L - (t + 1)) (by omega)).symm
          rwa [show L - (t + 1) + 1 = L - t by omega] at this
        · have := h.rep_sum (p := L - q) (q := L - p) (by omega) (by omega) he.symm h0 hq0 he0
          omega
        · simpa using h.stop
        · simpa using h.start
    · exact ⟨u, L - 1, ⟨h.walk, fun p q hpq hq he => absurd ⟨p, q, hpq, hq, he⟩ hr⟩, by omega,
        by omega, Or.inl ⟨h.start, h.stop⟩⟩
  -- the length bound
  have hne : u' 0 ≠ u' L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  have hbound : L = 1 ∨ L + 5 ≤ 2 * Fintype.card V := by
    rcases (by omega : L = 1 ∨ 3 ≤ L) with h1 | h3
    · exact Or.inl h1
    · obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hlc h3 hne
      right
      omega
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨u', L, c, hf, hcL, h.odd, hbound, h0, h1⟩
  · refine ⟨fun t => u' (L - t), L, L - 1 - c, hf.rev hcL, by omega, h.odd, hbound, ?_, ?_⟩
    · simpa using h1
    · simpa using h0
