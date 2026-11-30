-- Prove2me | Definitions.hex_f5.hex_5c.Def_CB_125
-- name    : CB_125
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:43:09.627681+00:00
-- url     : https://prove2.me/theorems/f55c0ef5-393a-52cf-b40d-6c1aa5b93109
-- title:
--   Coordinating Boundaries library, part 125
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.Out5` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_122`, `Definitions.Def_CB_67`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_b1.hex_4e.Def_CB_122
import Definitions.hex_2a.hex_78.Def_CB_67

section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem len_clean_better (L : LInst) (a b : LSched) (ha : feasB L a = true) (hb : feasB L b = true) :
    max a.length b.length ≤ (clean L (better L a b)).length := by
  have hc : clean L (better L a b) = better L a b := by unfold clean; rw [if_pos (feasB_better L a b)]
  have h1 := better_ge_left L a b
  have h2 := better_ge_right L a b
  unfold clean at h1 h2
  rw [if_pos ha] at h1; rw [if_pos hb] at h2
  rw [hc]; omega
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hI hP hR
theorem edge_info (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (e : ℕ × ℕ)
    (he : e ∈ edges (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2)) :
    ∃ (j : Fin I.n) (k : Fin P.len) (j' : Fin I.n) (i : Fin I.m) (u : ℕ),
      e.1 = j ∧ e.2 < (slots (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2)).length ∧
      (slots (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2)).getD e.2 (0, 0) = ((k : ℕ), (j' : ℕ)) ∧
      slotEx (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2) ((k : ℕ), (j' : ℕ)) = some ((i : ℕ), u) ∧
      s.store k (ω1 k) j' = some (i, (u : ℝ)) ∧
      max (I.r j) u + I.p j ≤ min (I.d j) (u + I.p j') := by
  unfold edges at he
  set hist := histOf pl cfg xq πq s ω1 ω2
  set sl := slots (pl, cfg, xq, πq) hist
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 he
  rw [List.mem_filter, List.mem_range] at hidx
  rw [List.mem_range, ofInst_len] at hj
  have hσ : sl.getD idx (0, 0) ∈ sl := by
    rw [List.getD_eq_getElem _ _ hidx.1]; exact List.getElem_mem _
  obtain ⟨k, j', hkj, hj'⟩ := (mem_slots hI hP hR ω1 ω2 hω1 _).1 hσ
  have hc := hidx.2
  rw [hkj] at hc
  have hcomp := (compat_iff hI hP hR ω1 ω2 hω1 ⟨j, hj⟩ k j' hj').2 hc
  obtain ⟨i, u, hex, hineq⟩ := hcomp
  have hex' := hex
  rw [slotEx_eq hI hP hR ω1 ω2 hω1 k j' hj'] at hex'
  cases hsl : slotEx (pl, cfg, xq, πq) hist ((k : ℕ), (j' : ℕ)) with
  | none => rw [hsl] at hex'; simp at hex'
  | some iu =>
    rw [hsl] at hex'
    simp only at hex'
    split_ifs at hex' with him
    simp only [Option.some.injEq, Prod.mk.injEq] at hex'
    obtain ⟨rfl, rfl⟩ := hex'
    have hstore : s.store k (ω1 k) j' = some (⟨iu.1, him⟩, (iu.2 : ℝ)) := by
      unfold ConfigSol.slotExec at hex
      simp only [hj', if_true] at hex
      exact hex
    refine ⟨⟨j, hj⟩, k, j', ⟨iu.1, him⟩, iu.2, rfl, hidx.1, hkj, by simpa using hsl, hstore, ?_⟩
    exact_mod_cast hineq
theorem matchS_ok (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) :
    feasB (ofInst I) (matchS (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2)) = true := by
  unfold matchS
  set hist := histOf pl cfg xq πq s ω1 ω2
  set sl := slots (pl, cfg, xq, πq) hist
  set E := edges (pl, cfg, xq, πq) (ofInst I) hist
  have hmm := (mmF_spec E).1
  have hval : ∀ e ∈ mmF E, ∃ (j : Fin I.n) (k : Fin P.len) (j' : Fin I.n) (i : Fin I.m) (u : ℕ),
      e.1 = j ∧ e.2 < sl.length ∧ sl.getD e.2 (0, 0) = ((k : ℕ), (j' : ℕ)) ∧
      ((slotEx (pl, cfg, xq, πq) hist (sl.getD e.2 (0, 0))).getD (0, 0)) = ((i : ℕ), u) ∧
      s.store k (ω1 k) j' = some (i, (u : ℝ)) ∧ max (I.r j) u + I.p j ≤ min (I.d j) (u + I.p j') := by
    intro e he
    obtain ⟨j, k, j', i, u, h1, h2, h3, h4, h5, h6⟩ := edge_info hI hP hR ω1 ω2 hω1 e (hmm.1 e he)
    exact ⟨j, k, j', i, u, h1, h2, h3, by rw [h3, h4]; rfl, h5, h6⟩
  refine feasB_of I _ ?_ ?_ ?_
  · rw [List.map_map]; exact hmm.2.1
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨j, k, j', i, u, h1, _, _, h4, _, h6⟩ := hval e he
    refine ⟨j, i, h1, by rw [h4], ?_, ?_⟩
    · simp only [h4, h1, job_ofInst]; exact le_max_left _ _
    · simp only [h4, h1, job_ofInst]; exact h6.trans (min_le_left _ _)
  · intro t ht t' ht' hne hmi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 ht'
    obtain ⟨j, k, j', i, u, h1, h2, h3, h4, h5, h6⟩ := hval e he
    obtain ⟨jj, kk, jj', ii, uu, h1', h2', h3', h4', h5', h6'⟩ := hval e' he'
    simp only [h4, h4'] at hmi ⊢
    have hii : i = ii := Fin.ext hmi
    subst hii
    have hee : e ≠ e' := fun h => hne (by rw [h])
    have h22 : e.2 ≠ e'.2 := fun h => hee (List.inj_on_of_nodup_map hmm.2.2 he he' h)
    have hslot : ((k : ℕ), (j' : ℕ)) ≠ ((kk : ℕ), (jj' : ℕ)) := by
      intro h
      rw [← h3, ← h3', List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h2'] at h
      exact h22 ((List.Nodup.getElem_inj_iff (slots_nodup hI hP hR ω1 ω2 hω1)).1 h)
    have hd := store_disj s hω1 k kk j' jj' i _ _ h5 h5' (fun h => hslot (by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1], by rw [h.2]⟩))
    rw [h1, h1', job_ofInst, job_ofInst]
    simp only
    have hm1 : max (I.r j) u + I.p j ≤ u + I.p j' := h6.trans (min_le_right _ _)
    have hm2 : max (I.r jj) uu + I.p jj ≤ uu + I.p jj' := h6'.trans (min_le_right _ _)
    have hu1 : u ≤ max (I.r j) u := le_max_right _ _
    have hu2 : uu ≤ max (I.r jj) uu := le_max_right _ _
    rcases hd with hd | hd
    · left; have : u + I.p j' ≤ uu := by exact_mod_cast hd
      omega
    · right; have : uu + I.p jj' ≤ u := by exact_mod_cast hd
      omega
theorem out_ge (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (hω2 : ω2 ∈ outcomes P K) :
    (max (s.Ax ω1) (s.Akeep (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j)
      (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2) : ℝ) ≤
    ((clean (ofInst I) (outG (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2))).length : ℝ) := by
  have hk := keepS_ok hI hP hR ω1 ω2 hω2
  have hm := matchS_ok hI hP hR ω1 ω2 hω1
  have hax := Ax_le hI hP hR ω1 ω2 hω1
  have := len_clean_better (ofInst I) _ _ hm hk.1
  unfold outG
  rw [hk.2]
  exact_mod_cast (max_le_max hax le_rfl).trans this
end Setting
end R3
end CoordBoundaries.Throughput
end


