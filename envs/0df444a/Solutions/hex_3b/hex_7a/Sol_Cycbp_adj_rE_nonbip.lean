-- Prove2me | solution 1 for Cycbp.adj_rE_nonbip
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:50:42.154395+00:00
-- url     : https://prove2.me/submissions/e50d088c-22db-4f2b-a514-00109a7fa077

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn
import Theorems.hex_84.hex_6c.Thm_Cycbp_adj_of_short_oddWalk
import Theorems.hex_a7.hex_bf.Thm_Cycbp_exists_foldWalk
import Theorems.hex_76.hex_7a.Thm_Cycbp_FoldWalk_card_arms
import Theorems.hex_bb.hex_f9.Thm_Cycbp_FoldWalk_midwalk
import Theorems.hex_5a.hex_83.Thm_Cycbp_FoldWalk_longwalk
import Theorems.hex_82.hex_88.Thm_Cycbp_nonBip_T_le_rE
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp

namespace Cycbp

universe u

variable {V : Type u}

/-- A walk function gives a `SimpleGraph.Walk` of the same length. -/
theorem WalkFn.exists_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (h : WalkFn G L u) :
    ∃ w : G.Walk (u 0) (u L), w.length = L := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) u L 0 (fun t ht => by simpa using h t ht)
  have hl : w.length = L := by
    have := congrArg List.length hw
    rw [SimpleGraph.Walk.length_support] at this
    simpa using this
  exact ⟨w.copy rfl (by simp), by simpa using hl⟩

end Cycbp

namespace Cycbp

/-- `2k³ ≤ (k-1)^j` for `j ≥ 5`. -/
theorem nonBip_cube_le {k j : ℕ} (hk : 4 ≤ k) (hj : 5 ≤ j) : 2 * k ^ 3 ≤ (k - 1) ^ j := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 4 := ⟨k - 4, by omega⟩
  have h5 : 2 * (a + 4) ^ 3 ≤ (a + 4 - 1) ^ 5 := by
    rw [show a + 4 - 1 = a + 3 by omega]
    have : 2 * (a + 4) ^ 3 + (a ^ 5 + 15 * a ^ 4 + 88 * a ^ 3 + 246 * a ^ 2 + 309 * a + 115) =
        (a + 3) ^ 5 := by ring
    omega
  exact le_trans h5 (Nat.pow_le_pow_right (by omega) hj)

end Cycbp

open Cycbp

theorem solution (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ¬ G.Colorable 2 → ∀ x y : V, x ≠ y → (proc k G (rE n k)).Adj x y := by
  set A := k + 4 * (k - 1) ^ 2 + 2 with hA
  set T := 2 + A ^ 2 with hT
  have hA6 : 6 ≤ A := by omega
  have hAA : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
  have hT8 : 8 ≤ T := by omega
  refine ⟨(k - 1) ^ T, fun n hn V _ G hcardn hconn hcard hτ hnb x y hxy => ?_⟩
  have hb : 1 < k - 1 := by omega
  have hTr : T ≤ rE n k := nonBip_T_le_rE hk (by omega) hn
  set r := rE n k with hr
  have hn2 : 2 ≤ n := by
    have : k - 1 ≤ (k - 1) ^ T := by
      calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
        _ ≤ (k - 1) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- (ii) 2n + k² − 5k ≤ b^r in ℤ
  have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ r := Nat.le_pow_clog hb _
  have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ r := by
    rw [← rE_arg_cast hk hn2]
    have : (((k - 1) ^ r : ℕ) : ℤ) = ((k : ℤ) - 1) ^ r := by
      push_cast [show 1 ≤ k by omega]; ring
    rw [← this]
    exact_mod_cast hclog
  -- (iii) 2k³ ≤ b^(r−1)
  have hi0 : 2 * k ^ 3 ≤ (k - 1) ^ (r - 1) := nonBip_cube_le hk (by omega)
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc k G r).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  by_cases hshort : L < 4 * (k - 1) ^ 2
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    have h := adj_of_short_oddWalk hk heven hconn hcard hτ hne w (by rw [hw]; exact hodd)
      (L := 4 * (k - 1) ^ 2) (by rw [hw]; omega)
    exact proc_mono k G hTr h
  push Not at hshort
  by_cases hmid : L + k ^ 3 ≤ (k - 1) ^ r
  · exact hf.midwalk hk heven hodd hcL hL hne hshort (by omega) hmid
  push Not at hmid
  have hb2 : 9 ≤ (k - 1) ^ 2 := by
    have : 3 ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  have hcn : (c : ℤ) + 2 ≤ n := by exact_mod_cast (le_trans hc1 hcardn)
  have hcn' : (L : ℤ) - c + 2 ≤ n := by
    have : L - c + 2 ≤ n := le_trans hc2 hcardn
    have h' : ((L - c + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast this
    push_cast [show c ≤ L by omega] at h'
    exact h'
  exact hf.longwalk hk heven hodd hcL hL hne hi0 hmid (by linarith) (by linarith)
