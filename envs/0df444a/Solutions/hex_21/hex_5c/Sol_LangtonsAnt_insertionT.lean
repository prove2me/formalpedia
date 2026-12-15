-- Prove2me | solution 1 for LangtonsAnt.insertionT
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:19.440702+00:00
-- url     : https://prove2.me/submissions/3a58969b-5c76-464d-ad45-56f3d4c36e91

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
import Theorems.hex_42.hex_31.Thm_LangtonsAnt_crossing_backward
import Theorems.hex_2b.hex_5f.Thm_LangtonsAnt_crossing_backward_pos
import Theorems.hex_88.hex_3a.Thm_LangtonsAnt_crossing_forward
import Theorems.hex_8b.hex_46.Thm_LangtonsAnt_crossing_forward_pos
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_2a.hex_36.Thm_LangtonsAnt_run_stretchN_high
import Theorems.hex_ea.hex_1a.Thm_LangtonsAnt_run_stretchN_low
import Theorems.hex_87.hex_00.Thm_LangtonsAnt_stretchN_pos_high
import Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P) {n : Nat} {σ : State} {s : Int}
    {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop}
    (h : GuardedT L P n σ s k τ s' m V) :
    run k σ = τ ∧ run (k + P * n * m) (stretchN L s n σ) = stretchN L s' n τ ∧
      ∀ t, t < k + P * n * m → V (run t (stretchN L s n σ)).pos := by
  induction h with
  | start => exact ⟨rfl, rfl, fun t ht => by omega⟩
  | @low k τ s' m V _ h1 h2 ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [run_add, e1]; rfl
    · have e : k + 1 + P * n * m = (k + P * n * m) + 1 := by omega
      rw [e, run_add, e2]
      exact run_stretchN_low L s' 1 n τ
        (fun i hi => by have e0 : i = 0 := by omega
                        rw [e0]; exact h1) h2
    · intro t ht
      by_cases h : t < k + P * n * m
      · exact Or.inl (hv t h)
      · have e : t = k + P * n * m := by omega
        right
        rw [e, e2, stretchN_pos_low L s' n τ (by omega)]
  | @high k τ s' m V _ h1 h2 ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [run_add, e1]; rfl
    · have e : k + 1 + P * n * m = (k + P * n * m) + 1 := by omega
      rw [e, run_add, e2]
      exact run_stretchN_high L s' 1 n τ
        (fun i hi => by
          by_cases e0 : i = 0
          · rw [e0]; exact h1
          · have e1' : i = 1 := by omega
            rw [e1']; exact h2)
    · intro t ht
      by_cases h : t < k + P * n * m
      · exact Or.inl (hv t h)
      · have e : t = k + P * n * m := by omega
        right
        rw [e, e2, stretchN_pos_high L s' n τ h1]
  | @seamUp k τ s' s'' m V _ hs hper hant ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    exact ⟨e1, by rw [e2, stretchN_seam L s' s'' hs n τ hper hant], hv⟩
  | @seamDown k τ s' s'' m V _ hs hper hant ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    exact ⟨e1, by rw [e2, ← stretchN_seam L s'' s' hs n τ hper hant], hv⟩
  | @forward k τ s' s'' m V _ hc ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    have e : k + P * n * (m + 1) = (k + P * n * m) + P * n := by rw [Nat.mul_succ, Nat.add_assoc]
    refine ⟨e1, ?_, ?_⟩
    · rw [e, run_add, e2]
      exact crossing_forward hP n τ s'' s' hc
    · intro t ht
      by_cases h : t < k + P * n * m
      · exact Or.inl (hv t h)
      · right
        have hr : t - (k + P * n * m) < P * n := by omega
        have hj : (t - (k + P * n * m)) / P < n := Nat.div_lt_of_lt_mul hr
        have hi : (t - (k + P * n * m)) % P < P := Nat.mod_lt _ hP
        have et : t = (k + P * n * m) + (P * ((t - (k + P * n * m)) / P) + (t - (k + P * n * m)) % P) := by
          rw [Nat.div_add_mod]; omega
        refine ⟨(t - (k + P * n * m)) / P, (t - (k + P * n * m)) % P, hj, hi, ?_⟩
        rw [et, run_add, e2]
        have key := crossing_forward_pos hP n τ s'' s' hc _ _ hj (Nat.le_of_lt hi)
        rw [← et]
        exact key
  | @backward k τ s' s'' m V _ hc ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    have e : k + P * n * (m + 1) = (k + P * n * m) + P * n := by rw [Nat.mul_succ, Nat.add_assoc]
    refine ⟨e1, ?_, ?_⟩
    · rw [e, run_add, e2]
      exact crossing_backward hP n τ s' s'' hc
    · intro t ht
      by_cases h : t < k + P * n * m
      · exact Or.inl (hv t h)
      · right
        have hr : t - (k + P * n * m) < P * n := by omega
        have hj : (t - (k + P * n * m)) / P < n := Nat.div_lt_of_lt_mul hr
        have hi : (t - (k + P * n * m)) % P < P := Nat.mod_lt _ hP
        have et : t = (k + P * n * m) + (P * ((t - (k + P * n * m)) / P) + (t - (k + P * n * m)) % P) := by
          rw [Nat.div_add_mod]; omega
        refine ⟨(t - (k + P * n * m)) / P, (t - (k + P * n * m)) % P, hj, hi, ?_⟩
        rw [et, run_add, e2]
        have key := crossing_backward_pos hP n τ s' s'' hc _ _ hj (Nat.le_of_lt hi)
        rw [← et]
        exact key
  | @weaken k τ s' m V V' _ hVV' ih =>
    obtain ⟨e1, e2, hv⟩ := ih
    exact ⟨e1, e2, fun t ht => hVV' _ (hv t ht)⟩
