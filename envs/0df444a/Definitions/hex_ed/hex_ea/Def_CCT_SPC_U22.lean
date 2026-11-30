-- Prove2me | Definitions.hex_ed.hex_ea.Def_CCT_SPC_U22
-- name    : CCT_SPC_U22
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:16.292445+00:00
-- url     : https://prove2.me/theorems/edea8641-4541-4a68-bba6-4c806c328e04
-- title:
--   Schedule-and-packing word program, support unit 22
-- statement:
--   Support unit 22 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPR1`, `SPR2`, `SPR3`, `SPR4`, `SPR5`, `SPR6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_cd.hex_37.Def_CCT_SPC_U2
import Definitions.hex_f6.hex_6c.Def_CCT_SPC_U4

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPR

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SP.SPP

def sprS (l : List IntegerArc) (u : ℕ) : ℕ :=
  ((l.filter (fun e => e.tail = u)).map IntegerArc.capacity).sum

def sprBlk (G : IntegerInput) (r v : ℕ) : List IntegerArc :=
  (firstTails (inArcs G r v)).map fun u =>
    ⟨u, v, (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum⟩

def sprP (G : IntegerInput) (r v : ℕ) : List IntegerArc := (List.range v).flatMap (sprBlk G r)

theorem spr_prep_eq (G : IntegerInput) (r : ℕ) : prepArcs G r = sprP G r G.n := rfl

theorem spr_P_succ (G : IntegerInput) (r v : ℕ) : sprP G r (v + 1) = sprP G r v ++ sprBlk G r v := by
  simp [sprP, List.range_succ, List.flatMap_append]

theorem spr_P_zero (G : IntegerInput) (r : ℕ) : sprP G r 0 = [] := by simp [sprP]

theorem spr_ft_append (l : List IntegerArc) (e : IntegerArc) :
    firstTails (l ++ [e]) = if e.tail ∈ firstTails l then firstTails l else firstTails l ++ [e.tail] := by
  unfold firstTails; rw [List.foldl_append]; rfl

theorem spr_S_append (l : List IntegerArc) (e : IntegerArc) (u : ℕ) :
    sprS (l ++ [e]) u = sprS l u + if e.tail = u then e.capacity else 0 := by
  unfold sprS
  by_cases h : e.tail = u <;> simp [h, List.filter_append]

theorem spr_S_nil (u : ℕ) : sprS [] u = 0 := by simp [sprS]

theorem spr_S_not (l : List IntegerArc) (u : ℕ) (h : u ∉ firstTails l) : sprS l u = 0 := by
  unfold sprS
  have : l.filter (fun e => e.tail = u) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hu
    exact h ((spp_mem_ft l u).2 ⟨e, he, by simpa using hu⟩)
  simp [this]

theorem spr_blk_getD (G : IntegerInput) (r v j : ℕ) (hj : j < (firstTails (inArcs G r v)).length) :
    (sprBlk G r v).getD j default =
      ⟨(firstTails (inArcs G r v)).getD j 0, v,
        sprS (inArcs G r v) ((firstTails (inArcs G r v)).getD j 0)⟩ := by
  unfold sprBlk sprS
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp

theorem spr_blk_len (G : IntegerInput) (r v : ℕ) :
    (sprBlk G r v).length = (firstTails (inArcs G r v)).length := by
  simp [sprBlk]

theorem spr_P_len (G : IntegerInput) (r v : ℕ) :
    (sprP G r v).length = ∑ w ∈ Finset.range v, (sprBlk G r w).length := by
  induction v with
  | zero => simp [spr_P_zero]
  | succ v ih => rw [spr_P_succ, List.length_append, ih, Finset.sum_range_succ]

theorem spr_getD_app_left (l1 l2 : List IntegerArc) (j : ℕ) (h : j < l1.length) :
    (l1 ++ l2).getD j default = l1.getD j default := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h]
  simp [List.getElem_append_left h]

theorem spr_getD_app_right (l1 l2 : List IntegerArc) (j : ℕ) (h : l1.length ≤ j) :
    (l1 ++ l2).getD j default = l2.getD (j - l1.length) default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

def sprKeep (r v : ℕ) (e : IntegerArc) : Prop := 0 < e.capacity ∧ e.tail ≠ v ∧ v ≠ r

instance (r v : ℕ) : DecidablePred (sprKeep r v) := fun e => by unfold sprKeep; infer_instance

theorem spr_range_map_getD (as : List IntegerArc) :
    (List.range as.length).map (fun i => as.getD i default) = as := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2]; rfl

theorem spr_bucket_map (as : List IntegerArc) (v : ℕ) :
    ((List.range as.length).filter (fun i => (as.getD i default).head = v)).map
      (fun i => as.getD i default) = as.filter (fun e => e.head = v) := by
  conv_rhs => rw [← spr_range_map_getD as]
  rw [List.filter_map]
  rfl

theorem spr_inArcs_eq (G : IntegerInput) (r v : ℕ) :
    (((List.range G.arcs.length).filter (fun i => (G.arcs.getD i default).head = v)).map
      (fun i => G.arcs.getD i default)).filter (sprKeep r v) = inArcs G r v := by
  rw [spr_bucket_map, List.filter_filter]
  unfold inArcs sprKeep
  by_cases h : v = r
  · simp [h]
  · rw [if_neg h]
    apply List.filter_congr
    intro e _
    by_cases h1 : e.head = v <;> by_cases h2 : e.tail = v <;> by_cases h3 : 0 < e.capacity <;>
      simp [h, h1, h2, h3]

theorem spr_keep_test (c u v r : ℕ) :
    (-((c : ℤ) * (((u : ℤ) - v) * ((u : ℤ) - v)) * (((v : ℤ) - r) * ((v : ℤ) - r))) < 0) ↔
      (0 < c ∧ u ≠ v ∧ v ≠ r) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hc; have : c = 0 := by omega
      subst this; simp at h
    · intro hu; subst hu; simp at h
    · intro hv; subst hv; simp at h
  · rintro ⟨hc, hu, hv⟩
    have a1 : (0 : ℤ) < c := by exact_mod_cast hc
    have a2 : (0 : ℤ) < ((u : ℤ) - v) * ((u : ℤ) - v) := by
      have : (u : ℤ) - v ≠ 0 := by omega
      exact mul_self_pos.2 this
    have a3 : (0 : ℤ) < ((v : ℤ) - r) * ((v : ℤ) - r) := by
      have : (v : ℤ) - r ≠ 0 := by omega
      exact mul_self_pos.2 this
    have := mul_pos (mul_pos a1 a2) a3
    linarith

theorem spr_blk_heads (G : IntegerInput) (r v : ℕ) : ∀ e ∈ sprBlk G r v, e.head = v := by
  intro e he; simp only [sprBlk, List.mem_map] at he; obtain ⟨u, _, rfl⟩ := he; rfl

theorem spr_count_head (G : IntegerInput) (r : ℕ) (v N : ℕ) :
    ((sprP G r N).filter (fun e => e.head = v)).length =
      if v < N then (sprBlk G r v).length else 0 := by
  induction N with
  | zero => simp [spr_P_zero]
  | succ N ih =>
    rw [spr_P_succ, List.filter_append, List.length_append, ih]
    by_cases hv : v = N
    · subst hv
      have : (sprBlk G r v).filter (fun e => e.head = v) = sprBlk G r v := by
        rw [List.filter_eq_self]; intro e he; simpa using spr_blk_heads G r v e he
      rw [this]; simp
    · have : (sprBlk G r N).filter (fun e => e.head = v) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; rw [spr_blk_heads G r N e he]; simp [Ne.symm hv]
      rw [this]
      by_cases h1 : v < N
      · simp [h1, show v < N + 1 by omega]
      · simp [h1, show ¬ v < N + 1 by omega]

theorem spr_indeg (G : IntegerInput) (r v : ℕ) (hv : v < G.n) :
    indegree (prepG G r).network v = (sprBlk G r v).length := by
  unfold indegree IntegerInput.network prepG
  simp only
  rw [List.filter_map, List.length_map]
  have := spr_count_head G r v G.n
  rw [if_pos hv, ← spr_prep_eq] at this
  rw [← this]
  rfl

theorem spr_blk_root (G : IntegerInput) (r : ℕ) : sprBlk G r r = [] := by
  simp [sprBlk, inArcs, firstTails]

theorem spr_amass (G : IntegerInput) (r v : ℕ) (hv : v < G.n) (hn : 1 ≤ G.n) :
    amass (prepG G r) r v =
      1 + (G.n * (sprBlk G r v).length + (G.n + (prepArcs G r).length) - 1) /
        (G.n + (prepArcs G r).length) := by
  unfold amass normalizedMass
  have hc : (prepG G r).network.vertices.card = G.n := by simp [prepG, IntegerInput.network]
  have hs : (prepG G r).network.size = G.n + (prepArcs G r).length := by
    simp [Network.size, prepG, IntegerInput.network]
  rw [hc, hs, spr_indeg G r v hv]
  split_ifs with h
  · subst h; rw [spr_blk_root]; simp
    exact Or.inr (Or.inl (by omega))
  · rfl

theorem spr_sum_blk (G : IntegerInput) (r : ℕ) :
    ∑ w ∈ Finset.range G.n, (sprBlk G r w).length = (prepArcs G r).length := by
  rw [spr_prep_eq, spr_P_len]

theorem spr_ceil_least (x M q : ℕ) (hM : 1 ≤ M) (h1 : x ≤ q * M) (h2 : ∀ j < q, j * M < x) :
    q = (x + M - 1) / M := by
  symm
  apply Nat.div_eq_of_lt_le
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp
    · have := h2 (q - 1) (by omega)
      have e : (q - 1) * M + M = q * M := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
  · rw [Nat.succ_mul]; omega

theorem spr_ceilSqrt_spec (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n ∧ ∀ j < ceilSqrt n, j * j < n := by
  unfold ceilSqrt
  split_ifs with h
  · refine ⟨h.ge, fun j hj => ?_⟩
    have : j * j < Nat.sqrt n * Nat.sqrt n := Nat.mul_self_lt_mul_self hj
    omega
  · refine ⟨(Nat.lt_succ_sqrt n).le, fun j hj => ?_⟩
    have hle : j ≤ Nat.sqrt n := by omega
    have h1 : j * j ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_self_le_mul_self hle
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    omega

theorem spr_ceilSqrt_least (n q : ℕ) (h1 : n ≤ q * q) (h2 : ∀ j < q, j * j < n) : q = ceilSqrt n := by
  obtain ⟨c1, c2⟩ := spr_ceilSqrt_spec n
  rcases lt_trichotomy q (ceilSqrt n) with h | h | h
  · have := c2 q h; omega
  · exact h
  · have := h2 _ h; omega

theorem spr_clog_least (x k : ℕ) (h1 : x ≤ 2 ^ k) (h2 : ∀ j < k, 2 ^ j < x) : k = Nat.clog 2 x := by
  have a := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 h1
  rcases Nat.lt_or_ge (Nat.clog 2 x) k with h | h
  · have := h2 _ h
    have b := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).1 (le_refl (Nat.clog 2 x))
    omega
  · omega

theorem spr_lt_clog (x j : ℕ) (h : 2 ^ j < x) : j < Nat.clog 2 x := by
  by_contra hc
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).1 (show Nat.clog 2 x ≤ j by omega)
  omega

theorem spr_clog_le_size (x : ℕ) : Nat.clog 2 x ≤ Nat.size x := by
  apply (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2
  exact (Nat.lt_size_self x).le

end ChenCapacityTerminals.Exact.SP.SPR


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPR

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.HV

def sprT (G : IntegerInput) (i : ℕ) : ℕ := (G.arcs.getD i default).tail
def sprH (G : IntegerInput) (i : ℕ) : ℕ := (G.arcs.getD i default).head
def sprC (G : IntegerInput) (i : ℕ) : ℕ := (G.arcs.getD i default).capacity

theorem spr_getD_mem (G : IntegerInput) (i : ℕ) (hi : i < G.arcs.length) :
    G.arcs.getD i default ∈ G.arcs := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem spr_T_lt (G : IntegerInput) (hG : G.Valid) (i : ℕ) (hi : i < G.arcs.length) : sprT G i < G.n :=
  (hG.2 _ (spr_getD_mem G i hi)).1

theorem spr_H_lt (G : IntegerInput) (hG : G.Valid) (i : ℕ) (hi : i < G.arcs.length) : sprH G i < G.n :=
  (hG.2 _ (spr_getD_mem G i hi)).2

theorem spr_C_le (G : IntegerInput) (i : ℕ) (hi : i < G.arcs.length) : sprC G i ≤ tcap G := by
  unfold sprC tcap
  exact List.le_sum_of_mem (List.mem_map_of_mem (spr_getD_mem G i hi))

theorem spr_reach_step (G : IntegerInput) (r i : ℕ) (hi : i < G.arcs.length)
    (h : PositiveReachable G.network r (sprT G i)) (hc : 0 < sprC G i) :
    PositiveReachable G.network r (sprH G i) := by
  refine Relation.ReflTransGen.tail h ⟨⟨sprT G i, sprH G i, (sprC G i : ℝ)⟩, ?_, rfl, rfl, ?_⟩
  · simp only [IntegerInput.network, List.mem_map]
    exact ⟨_, spr_getD_mem G i hi, rfl⟩
  · show (0 : ℝ) < (sprC G i : ℝ); exact_mod_cast hc

theorem spr_reach_closed (G : IntegerInput) (r : ℕ) (P : ℕ → Prop) (hr : P r)
    (hcl : ∀ i < G.arcs.length, P (sprT G i) → 0 < sprC G i → P (sprH G i)) :
    ∀ v, PositiveReachable G.network r v → P v := by
  intro v hv
  induction hv with
  | refl => exact hr
  | tail _ hbc ih =>
    obtain ⟨e, he, rfl, rfl, hcap⟩ := hbc
    simp only [IntegerInput.network, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hg : G.arcs.getD i default = G.arcs[i] := List.getD_eq_getElem _ _ hi
    have hcap' : (0 : ℝ) < (G.arcs[i].capacity : ℝ) := hcap
    have := hcl i hi (by unfold sprT; rw [hg]; exact ih) (by unfold sprC; rw [hg]; exact_mod_cast hcap')
    unfold sprH at this; rw [hg] at this; exact this

theorem spr_reachSet_eq (G : IntegerInput) (hG : G.Valid) (r : ℕ) (QS : Finset ℕ)
    (hsub : QS ⊆ Finset.range G.n) (hre : ∀ w ∈ QS, PositiveReachable G.network r w) (hr : r ∈ QS)
    (hcl : ∀ i < G.arcs.length, sprT G i ∈ QS → 0 < sprC G i → sprH G i ∈ QS) :
    reachSet G r = QS := by
  ext w
  simp only [reachSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hw⟩; exact spr_reach_closed G r (· ∈ QS) hr hcl w hw
  · intro hw; exact ⟨Finset.mem_range.1 (hsub hw), hre w hw⟩

theorem spr_reach_full (G : IntegerInput) (QS : Finset ℕ) (hsub : QS ⊆ Finset.range G.n) :
    QS = Finset.range G.n ↔ QS.card = G.n := by
  constructor
  · rintro rfl; simp
  · intro h; exact Finset.eq_of_subset_of_card_le hsub (by simp [h])

theorem spr_cnt_sum_le (kf : ℕ → ℕ) (S : Finset ℕ) (N : ℕ) : ∑ u ∈ S, csr_cnt kf N u ≤ N := by
  induction N with
  | zero => simp [csr_cnt]
  | succ N ih =>
    simp only [csr_cnt_succ, Finset.sum_add_distrib]
    have : ∑ u ∈ S, (if kf N = u then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]; split_ifs <;> simp
    omega

theorem spr_cnt_sum_range (kf : ℕ → ℕ) (N n : ℕ) (h : ∀ i < N, kf i < n) :
    ∑ u ∈ Finset.range n, csr_cnt kf N u = N := by
  induction N with
  | zero => simp [csr_cnt]
  | succ N ih =>
    simp only [csr_cnt_succ, Finset.sum_add_distrib]
    rw [ih (fun i hi => h i (by omega)), Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (h N (by omega)))]

theorem spr_sum_image_le (kf : ℕ → ℕ) (N t : ℕ) (Qf : ℕ → ℕ)
    (hinj : ∀ j1 < t, ∀ j2 < t, Qf j1 = Qf j2 → j1 = j2) :
    ∑ j ∈ Finset.range t, csr_cnt kf N (Qf j) ≤ N := by
  rw [← Finset.sum_image (f := fun u => csr_cnt kf N u) (s := Finset.range t) (g := Qf)
    (fun a ha b hb hab => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) hab)]
  exact spr_cnt_sum_le kf _ N

theorem spr_aw_getD (as : List IntegerArc) (i : ℕ) (hi : i < as.length) :
    (arcWords as).getD (3 * i) 0 = ((as.getD i default).tail : ℤ) ∧
    (arcWords as).getD (3 * i + 1) 0 = ((as.getD i default).head : ℤ) ∧
    (arcWords as).getD (3 * i + 2) 0 = ((as.getD i default).capacity : ℤ) := by
  induction as generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have e : arcWords (a :: as) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords as := by
      simp [arcWords, List.flatMap_cons]
    rw [e]
    rcases i with _ | i
    · simp
    · have hi' : i < as.length := by simpa using hi
      obtain ⟨h1, h2, h3⟩ := ih i hi'
      have q : ∀ k, 3 * (i + 1) + k = 3 + (3 * i + k) := fun k => by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (i + 1) = 3 + 3 * i by ring, List.getD_append_right _ _ _ _ (by simp)]
        simpa using h1
      · rw [q 1, List.getD_append_right _ _ _ _ (by simp)]; simpa using h2
      · rw [q 2, List.getD_append_right _ _ _ _ (by simp)]; simpa using h3

theorem spr_iw_head (G : IntegerInput) (r : ℕ) :
    (inputWords G (some r)).getD 0 0 = G.n ∧ (inputWords G (some r)).getD 1 0 = G.arcs.length ∧
    (inputWords G (some r)).getD 2 0 = ((r + 1 : ℕ) : ℤ) := by
  simp [inputWords]

theorem spr_getD3 (a b c : ℤ) (l : List ℤ) (k : ℕ) : ([a, b, c] ++ l).getD (3 + k) 0 = l.getD k 0 := by
  rw [Nat.add_comm]; rfl

theorem spr_iw_arc (G : IntegerInput) (r i : ℕ) (hi : i < G.arcs.length) :
    (inputWords G (some r)).getD (3 + 3 * i) 0 = sprT G i ∧
    (inputWords G (some r)).getD (3 + 3 * i + 1) 0 = sprH G i ∧
    (inputWords G (some r)).getD (3 + 3 * i + 2) 0 = sprC G i := by
  obtain ⟨h1, h2, h3⟩ := spr_aw_getD G.arcs i hi
  unfold inputWords
  refine ⟨?_, ?_, ?_⟩
  · rw [spr_getD3, h1]; rfl
  · rw [show 3 + 3 * i + 1 = 3 + (3 * i + 1) by ring, spr_getD3, h2]; rfl
  · rw [show 3 + 3 * i + 2 = 3 + (3 * i + 2) by ring, spr_getD3, h3]; rfl

theorem spr_aw_bound (G : IntegerInput) (hG : G.Valid) :
    ∀ x ∈ arcWords G.arcs, 0 ≤ x ∧ x ≤ (G.n + tcap G : ℕ) := by
  intro x hx
  simp only [arcWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨e, he, hx⟩ := hx
  have h1 := hG.2 e he
  have h2 : e.capacity ≤ tcap G := List.le_sum_of_mem (List.mem_map_of_mem he)
  rcases hx with rfl | rfl | rfl <;> constructor <;> push_cast <;> omega

theorem spr_iw_bound (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (j : ℕ) :
    0 ≤ (inputWords G (some r)).getD j 0 ∧
      (inputWords G (some r)).getD j 0 ≤ (G.n + G.arcs.length + tcap G : ℕ) := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (inputWords G (some r))[j]? with _ | x
  · simp only [Option.getD_none]; constructor <;> positivity
  · have hx := List.mem_of_getElem? h
    simp only [Option.getD_some]
    simp only [inputWords, List.cons_append, List.mem_cons, List.nil_append] at hx
    rcases hx with rfl | rfl | rfl | hx
    · constructor <;> push_cast <;> omega
    · constructor <;> push_cast <;> omega
    · constructor <;> push_cast <;> omega
    · obtain ⟨a, b⟩ := spr_aw_bound G hG x hx
      constructor <;> push_cast at * <;> omega

theorem spr_aw_len (as : List IntegerArc) : (arcWords as).length = 3 * as.length := by
  induction as with
  | nil => simp [arcWords]
  | cons a as ih =>
    have e : arcWords (a :: as) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords as := by
      simp [arcWords, List.flatMap_cons]
    rw [e, List.length_append, ih]; simp; ring

theorem spr_iw_zero (G : IntegerInput) (r j : ℕ) (hj : 3 + 3 * G.arcs.length ≤ j) :
    (inputWords G (some r)).getD j 0 = 0 := by
  apply List.getD_eq_default
  simp [inputWords, spr_aw_len]; omega

end ChenCapacityTerminals.Exact.SP.SPR


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def qN : Fin NV := 8
def qM : Fin NV := 9
def qR : Fin NV := 10
def qL0 : Fin NV := 11
def q3 : Fin NV := 12
def qI : Fin NV := 13
def qC : Fin NV := 14
def qT : Fin NV := 15
def qH : Fin NV := 16
def qU : Fin NV := 17
def qJ : Fin NV := 18
def qJE : Fin NV := 19
def qCO : Fin NV := 20
def qCI : Fin NV := 21
def qX : Fin NV := 22
def qY : Fin NV := 23
def qZ : Fin NV := 24
def qW : Fin NV := 25
def qV : Fin NV := 26
def qCV : Fin NV := 27
def qMP : Fin NV := 28
def qTC : Fin NV := 29
def qV1 : Fin NV := 30
def qB : Fin NV := 31
def qMM : Fin NV := 32
def qQ : Fin NV := 33
def qD : Fin NV := 34
def qP : Fin NV := 35
def qK : Fin NV := 36
def qS : Fin NV := 37

def bIT : Fin NA := 0
def bIH : Fin NA := 1
def bIC : Fin NA := 14
def bS1 : Fin NA := 3
def bO1 : Fin NA := 4
def bW1 : Fin NA := 5
def bVis : Fin NA := 6
def bQ : Fin NA := 7
def bS2 : Fin NA := 8
def bO2 : Fin NA := 9
def bW2 : Fin NA := 15
def bMk : Fin NA := 11
def bPs : Fin NA := 12
def bInd : Fin NA := 13

def sprHdr : HS := seqs [
  .setc tvONE 1, .setc q3 3,
  .setc qX 0, .eget qN qX,
  .setc qX 1, .eget qM qX,
  .setc qX 2, .eget qR qX, .sub qR qR tvONE,
  .mul qL0 qM q3, .add qL0 qL0 q3,
  .add qX qL0 qN, .mov gFP qX]

def sprCopyBody : HS := seqs [
  .mul qX qI q3, .add qX qX q3, .eget qY qX, .aset bIT qI qY,
  .add qX qX tvONE, .eget qY qX, .aset bIH qI qY,
  .add qX qX tvONE, .eget qY qX, .aset bIC qI qY]

def sprCopy : HS := hfor qI qC qM tvONE sprCopyBody

def sprCsr1 : HS := csrProg bIT bS1 bO1 bW1 qM qN

def sprBfsInit : HS := seqs [
  .setc qX 0, .aset bQ qX qR, .aset bVis qR tvONE, .setc qT 1, .setc qH 0, .sub qCO qH qT]

def sprPush : HS := seqs [.aset bVis qW tvONE, .aset bQ qT qW, .add qT qT tvONE]

def sprClamp : HS := .ite qI (.setc qI 0) .skip

def sprBfsIn2 : HS := seqs [
  .aget qW bIH qI, .aget qZ bIC qI, .aget qY bVis qW,
  .sub qY tvONE qY, .mul qY qY qZ, .setc qX 0, .sub qY qX qY,
  .ite qY sprPush .skip,
  .add qJ qJ tvONE, .sub qCI qJ qJE]

def sprBfsIn : HS := .seq (.aget qI bO1 qJ) (.seq sprClamp sprBfsIn2)

def sprBfsPre : HS := seqs [
  .aget qU bQ qH, .aget qJ bS1 qU, .add qX qU tvONE, .aget qJE bS1 qX, .sub qCI qJ qJE]

def sprBfsPost : HS := seqs [.add qH qH tvONE, .sub qCO qH qT]

def sprBfsOut : HS := .seq sprBfsPre (.seq (.loop qCI sprBfsIn) sprBfsPost)

def sprBfs : HS := .seq sprBfsInit (.loop qCO sprBfsOut)

def sprUnreach : HS := .seq (.setc gL 1)
  (hfor qI qC qN tvONE (seqs [.add qX qL0 qI, .aget qY bVis qI, .sub qY tvONE qY, .eset qX qY]))

def sprNew : HS := seqs [
  .aset bMk qU qV1, .aset bPs qU qMP, .aset aPT qMP qU, .aset aPH qMP qV, .aset aPC qMP qZ,
  .add qMP qMP tvONE]

def sprOld : HS := seqs [.aget qX bPs qU, .aget qY aPC qX, .add qY qY qZ, .aset aPC qX qY]

def sprKeepB : HS := seqs [.add qTC qTC qZ, .aget qW bMk qU, .sub qX qW qV1, .ite qX sprNew sprOld]

def sprCoTest : HS := seqs [
  .aget qU bIT qI, .aget qZ bIC qI,
  .sub qX qU qV, .mul qX qX qX, .sub qY qV qR, .mul qY qY qY, .mul qX qX qY, .mul qX qX qZ,
  .setc qY 0, .sub qX qY qX]

def sprCoTail : HS := seqs [.add qJ qJ tvONE, .sub qCI qJ qJE]

def sprCoIn2 : HS := .seq sprCoTest (.seq (.ite qX sprKeepB .skip) sprCoTail)

def sprCoIn : HS := .seq (.aget qI bO2 qJ) (.seq sprClamp sprCoIn2)

def sprCoPre : HS := seqs [
  .mov qB qMP, .add qV1 qV tvONE, .aget qJ bS2 qV, .aget qJE bS2 qV1, .sub qCI qJ qJE]

def sprCoPost : HS := seqs [.sub qX qMP qB, .aset bInd qV qX]

def sprCoBody : HS := .seq sprCoPre (.seq (.loop qCI sprCoIn) sprCoPost)

def sprCoal : HS := .seq (seqs [.setc qMP 0, .setc qTC 0]) (hfor qV qCV qN tvONE sprCoBody)

def sprMaPre : HS := seqs [.aget qD bInd qV, .mul qX qN qD, .setc qQ 0, .setc qY 0, .sub qCI qY qX]

def sprMaIn : HS := seqs [.add qQ qQ tvONE, .mul qY qQ qMM, .sub qCI qY qX]

def sprMaPost : HS := seqs [.add qQ qQ tvONE, .aset aMA qV qQ]

def sprMaBody : HS := .seq sprMaPre (.seq (.loop qCI sprMaIn) sprMaPost)

def sprMass : HS := .seq (.add qMM qN qMP) (hfor qV qCV qN tvONE sprMaBody)

def sprScIn : HS := seqs [.add qP qP qP, .add qK qK tvONE, .sub qCI qP qTC]

def sprScales : HS := .seq (seqs [.setc qP 1, .setc qK 0, .sub qCI qP qTC]) (.loop qCI sprScIn)

def sprSqIn : HS := seqs [.add qS qS tvONE, .mul qY qS qS, .sub qCI qY qN]

def sprSqrt : HS := .seq (seqs [.setc qS 0, .setc qY 0, .sub qCI qY qN]) (.loop qCI sprSqIn)

def sprStores : HS := seqs [
  .setc qX 0, .aset aG qX qMP, .setc qX 1, .add qY qN qMP, .aset aG qX qY,
  .setc qX 2, .aset aG qX qTC, .setc qX 3, .aset aG qX qK, .setc qX 4, .aset aG qX qS,
  .setc qX 5, .aset aG qX qL0, .mov gN qN, .mov gR qR]

def sprReach : HS := seqs [.setc gL 0, csrProg bIH bS2 bO2 bW2 qM qN, sprCoal, sprMass, sprScales,
  sprSqrt, sprStores]

def sprBranch : HS := .seq (.sub qX qT qN) (.ite qX sprUnreach sprReach)

def prepProg : HS := seqs [sprHdr, sprCopy, sprCsr1, sprBfs, sprBranch]

def sprU : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ _ _ => 30
  | .aset _ _ _ => 30
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => sprU a + sprU b
  | .ite _ a b => max (sprU a) (sprU b) + 5
  | .loop _ _ => 0
  | .flow _ _ => 0

theorem spr_wcost_le : ∀ s, wcost s ≤ sprU s
  | .skip => le_refl _
  | .setc _ _ => le_refl _
  | .mov _ _ => le_refl _
  | .add _ _ _ => le_refl _
  | .sub _ _ _ => le_refl _
  | .mul _ _ _ => le_refl _
  | .aget _ t _ => cA_le t
  | .aset t _ _ => cA_le t
  | .eget _ _ => le_refl _
  | .eset _ _ => le_refl _
  | .seq a b => Nat.add_le_add (spr_wcost_le a) (spr_wcost_le b)
  | .ite _ a b => Nat.add_le_add_right (max_le_max (spr_wcost_le a) (spr_wcost_le b)) _
  | .loop _ _ => le_refl _
  | .flow _ _ => le_refl _

theorem spr_wp_runs {K : ℕ} (s : HS) (Q : ISt → Prop) (A : ISt) (c : ℕ) (hc : sprU s ≤ c)
    (h : wp K s Q A) : IRuns K s A c Q :=
  (wp_ok s Q A h).mono ((spr_wcost_le s).trans hc) (fun _ h => h)

theorem spr_run3 {K : ℕ} (pre mid post : HS) (A : ISt) (c : ℕ) (Q : ISt → Prop)
    (h : wp K pre (fun B => IRuns K mid B c (fun C => wp K post Q C)) A) :
    IRuns K (.seq pre (.seq mid post)) A (sprU pre + c + sprU post) Q := by
  have h1 := spr_wp_runs pre _ A _ (le_refl _) h
  have := IRuns.seq h1 (fun B hB => IRuns.seq hB (fun C hC => spr_wp_runs post Q C _ (le_refl _) hC))
  exact this.mono (by omega) (fun _ h => h)

theorem spr_run2 {K : ℕ} (pre mid : HS) (A : ISt) (c : ℕ) (Q : ISt → Prop)
    (h : wp K pre (fun B => IRuns K mid B c Q) A) :
    IRuns K (.seq pre mid) A (sprU pre + c) Q :=
  IRuns.seq (spr_wp_runs pre _ A _ (le_refl _) h) (fun _ h => h)

theorem spr_U_hdr : sprU sprHdr ≤ 100 := by decide
theorem spr_U_copy : sprU sprCopyBody ≤ 200 := by decide
theorem spr_U_cotest : sprU sprCoTest ≤ 200 := by decide
theorem spr_U_cotail : sprU sprCoTail ≤ 2 := by decide
theorem spr_U_new : sprU sprNew ≤ 200 := by decide
theorem spr_U_old : sprU sprOld ≤ 200 := by decide
theorem spr_U_keep : sprU sprKeepB ≤ 300 := by decide
theorem spr_U_bfsin : sprU sprBfsIn2 ≤ 400 := by decide
theorem spr_U_stores : sprU sprStores ≤ 400 := by decide

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

structure sprFr (vs : List (Fin NV)) (as : List (Fin NA)) (A B : ISt) : Prop where
  fv : ∀ x, x ∉ vs → B.v x = A.v x
  fa : ∀ t, t ∉ as → B.a t = A.a t
  fe : B.e = A.e

theorem sprFr_refl (vs : List (Fin NV)) (as : List (Fin NA)) (A : ISt) : sprFr vs as A A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem sprFr_trans {vs : List (Fin NV)} {as : List (Fin NA)} {A B C : ISt} (h1 : sprFr vs as A B)
    (h2 : sprFr vs as B C) : sprFr vs as A C :=
  ⟨fun x hx => (h2.fv x hx).trans (h1.fv x hx), fun t ht => (h2.fa t ht).trans (h1.fa t ht),
    h2.fe.trans h1.fe⟩

theorem sprFr_mono {vs vs' : List (Fin NV)} {as as' : List (Fin NA)} {A B : ISt} (h : sprFr vs as A B)
    (hv : ∀ x ∈ vs, x ∈ vs') (ha : ∀ t ∈ as, t ∈ as') : sprFr vs' as' A B :=
  ⟨fun x hx => h.fv x (fun h' => hx (hv x h')), fun t ht => h.fa t (fun h' => ht (ha t h')), h.fe⟩

theorem sprFr_setv {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (x : Fin NV) (w : ℤ)
    (hx : x ∈ vs) (h : sprFr vs as A B) : sprFr vs as A (B.setv x w) := by
  refine ⟨fun y hy => ?_, h.fa, h.fe⟩
  have : y ≠ x := fun e => hy (e ▸ hx)
  simp [this, h.fv y hy]

theorem sprFr_seta {vs : List (Fin NV)} {as : List (Fin NA)} {A B : ISt} (t : Fin NA) (k : ℕ) (w : ℤ)
    (ht : t ∈ as) (h : sprFr vs as A B) : sprFr vs as A (B.seta t k w) := by
  refine ⟨h.fv, fun s hs => ?_, h.fe⟩
  have : s ≠ t := fun e => hs (e ▸ ht)
  funext l; simp [this, h.fa s hs]

theorem sprFr_csr {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B)
    (vs : List (Fin NV)) (hv : ∀ x : Fin NV, x.val < 8 → x ∈ vs) (as : List (Fin NA))
    (hs : st ∈ as) (ho : ord ∈ as) (htm : tmp ∈ as) : sprFr vs as A B := by
  refine ⟨fun x hx => h.1 x ?_, fun t ht => h.2.1 t ?_ ?_ ?_, h.2.2⟩
  · by_contra hc; exact hx (hv x (by omega))
  · intro e; exact ht (e ▸ hs)
  · intro e; exact ht (e ▸ ho)
  · intro e; exact ht (e ▸ htm)

theorem spr_abs_nat (K a : ℕ) (h : a ≤ K) : |(a : ℤ)| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

theorem spr_abs_mul (a b : ℤ) (A B : ℕ) (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ ((A * B : ℕ) : ℤ) := by
  rw [abs_mul]; push_cast
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem spr_iwin (K i : ℕ) (h : 100 + 32 * i + 32 ≤ K) : IWin K (i : ℤ) :=
  ⟨by positivity, by exact_mod_cast h⟩

def sprS5 (G : IntegerInput) : ℕ := G.n + G.arcs.length + tcap G + 2

def SprK (G : IntegerInput) (K : ℕ) : Prop := 1000 * sprS5 G ^ 5 ≤ K

theorem spr_K_lin (G : IntegerInput) (K : ℕ) (hK : SprK G K) :
    1000 * sprS5 G ≤ K ∧ 1000 * sprS5 G ^ 2 ≤ K ∧ 1000 * sprS5 G ^ 4 ≤ K := by
  unfold SprK at hK
  have h1 : 1 ≤ sprS5 G := by unfold sprS5; omega
  have a : sprS5 G ≤ sprS5 G ^ 5 := Nat.le_self_pow (by norm_num) _
  have b : sprS5 G ^ 2 ≤ sprS5 G ^ 5 := Nat.pow_le_pow_right h1 (by norm_num)
  have c : sprS5 G ^ 4 ≤ sprS5 G ^ 5 := Nat.pow_le_pow_right h1 (by norm_num)
  omega

def sprA0 (G : IntegerInput) (r : ℕ) : ISt :=
  ⟨fun _ => 0, fun _ _ => 0, fun j => (inputWords G (some r)).getD j 0⟩

structure SprBase (G : IntegerInput) (r : ℕ) (A : ISt) : Prop where
  hone : A.v tvONE = 1
  hthree : A.v q3 = 3
  hn : A.v qN = G.n
  hm : A.v qM = G.arcs.length
  hr : A.v qR = r
  hl0 : A.v qL0 = 3 + 3 * G.arcs.length
  hfp : A.v gFP = 3 + 3 * G.arcs.length + G.n
  he : A.e = (sprA0 G r).e
  harcs : ∀ i < G.arcs.length, A.a bIT i = sprT G i ∧ A.a bIH i = sprH G i ∧ A.a bIC i = sprC G i

def sprBV : List (Fin NV) := [tvONE, q3, qN, qM, qR, qL0, gFP]
def sprBA : List (Fin NA) := [bIT, bIH, bIC]

theorem SprBase.tr {G : IntegerInput} {r : ℕ} {A B : ISt} (h : SprBase G r A)
    (hv : ∀ x ∈ sprBV, B.v x = A.v x) (ha : ∀ t ∈ sprBA, B.a t = A.a t) (he : B.e = A.e) :
    SprBase G r B := by
  simp only [sprBV, sprBA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hv ha
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hv
  obtain ⟨a1, a2, a3⟩ := ha
  exact ⟨v1 ▸ h.hone, v2 ▸ h.hthree, v3 ▸ h.hn, v4 ▸ h.hm, v5 ▸ h.hr, v6 ▸ h.hl0, v7 ▸ h.hfp,
    he ▸ h.he, fun i hi => by rw [a1, a2, a3]; exact h.harcs i hi⟩

theorem SprBase.fr {G : IntegerInput} {r : ℕ} {A B : ISt} {vs : List (Fin NV)} {as : List (Fin NA)}
    (h : SprBase G r A) (hf : sprFr vs as A B) (hv : ∀ x ∈ sprBV, x ∉ vs) (ha : ∀ t ∈ sprBA, t ∉ as) :
    SprBase G r B :=
  h.tr (fun x hx => hf.fv x (hv x hx)) (fun t ht => hf.fa t (ha t ht)) hf.fe

theorem spr_hdr (K : ℕ) (G : IntegerInput) (r : ℕ) (hr : r < G.n) (hK : SprK G K) :
    IRuns K sprHdr (sprA0 G r) 100 (fun A => A.v tvONE = 1 ∧ A.v q3 = 3 ∧ A.v qN = G.n ∧
      A.v qM = G.arcs.length ∧ A.v qR = r ∧ A.v qL0 = 3 + 3 * G.arcs.length ∧
      A.v gFP = 3 + 3 * G.arcs.length + G.n ∧ A.a = (sprA0 G r).a ∧ A.e = (sprA0 G r).e) := by
  have hl := (spr_K_lin G K hK).1
  unfold sprS5 at hl
  obtain ⟨h0, h1, h2⟩ := spr_iw_head G r
  apply spr_wp_runs _ _ _ _ spr_U_hdr
  rw [List.getD_eq_getElem?_getD] at h0 h1 h2
  simp [sprHdr, seqs, wp, sprA0, qX, qN, qM, qR, qL0, q3, tvONE, gFP, h0, h1, h2]
  and_intros
  all_goals first | omega | (push_cast; omega) | (rw [abs_le]; constructor <;> push_cast <;> omega) | ring

theorem spr_copy (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (A : ISt) (h1 : A.v tvONE = 1) (h3 : A.v q3 = 3) (hm : A.v qM = G.arcs.length)
    (he : A.e = (sprA0 G r).e) :
    IRuns K sprCopy A (G.arcs.length * (200 + 7) + 10) (fun B =>
      sprFr [qI, qC, qX, qY] [bIT, bIH, bIC] A B ∧
      ∀ i < G.arcs.length, B.a bIT i = sprT G i ∧ B.a bIH i = sprH G i ∧ B.a bIC i = sprC G i) := by
  have hl := (spr_K_lin G K hK).1
  unfold sprS5 at hl
  refine ifor_runs_le qI qC qM tvONE (by decide) (by decide) (by decide) _ G.arcs.length 200
    (fun k B => sprFr [qI, qC, qX, qY] [bIT, bIH, bIC] A B ∧
      ∀ i < k, B.a bIT i = sprT G i ∧ B.a bIH i = sprH G i ∧ B.a bIC i = sprC G i)
    A hm h1 (by decide) (by decide) (by omega) ?_ ⟨sprFr_refl _ _ _, fun i hi => absurd hi (by omega)⟩ ?_
  · intro k B w h
    exact ⟨⟨sprFr_setv _ _ (by decide) h.1, h.2⟩, ⟨sprFr_setv _ _ (by decide) h.1, h.2⟩⟩
  · intro k hk B hI hi hc ho
    obtain ⟨hf, ha⟩ := hI
    have hb3 : B.v q3 = 3 := by rw [hf.fv q3 (by decide)]; exact h3
    have hbe : B.e = (sprA0 G r).e := hf.fe.trans he
    obtain ⟨e1, e2, e3⟩ := spr_iw_arc G r k hk
    rw [List.getD_eq_getElem?_getD] at e1 e2 e3
    apply spr_wp_runs _ _ _ _ spr_U_copy
    simp only [qI, qX, qY, q3, tvONE, qC, bIT, bIH, bIC] at hi hb3 ho ha hf ⊢
    have x1 : (k : ℤ) * 3 + 3 = ((3 + 3 * k : ℕ) : ℤ) := by push_cast; ring
    have x2 : (k : ℤ) * 3 + 3 + 1 = ((3 + 3 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have x3 : (k : ℤ) * 3 + 3 + 1 + 1 = ((3 + 3 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    simp only [wp, sprCopyBody, seqs]
    simp only [qI, qX, qY, q3, tvONE, qC, bIT, bIH, bIC]
    have y1 : (3 + 3 * (k : ℤ)).toNat = 3 + 3 * k := by omega
    have y2 : (3 + 3 * (k : ℤ) + 1).toNat = 3 + 3 * k + 1 := by omega
    have y3 : (3 + 3 * (k : ℤ) + 1 + 1).toNat = 3 + 3 * k + 2 := by omega
    have z1 : ((k : ℤ) * 3 + 3).toNat = 3 + 3 * k := by omega
    have z2 : ((k : ℤ) * 3 + 3 + 1).toNat = 3 + 3 * k + 1 := by omega
    have z3 : ((k : ℤ) * 3 + 3 + 1 + 1).toNat = 3 + 3 * k + 2 := by omega
    simp only [qC] at hc
    simp [hi, hb3, ho, hbe, sprA0, y1, y2, y3, z1, z2, z3, e1, e2, e3, hc]
    and_intros
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | exact spr_iwin K k (by omega)
      | (repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
         exact hf)
      | (intro i hik
         by_cases e : i = k
         · subst e; simp [y1, y2, y3, z1, z2, z3, e1, e2, e3]
         · have := ha i (by omega); simp [e, this])
      | skip

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_seta_a_ne (A : ISt) (t s : Fin NA) (k : ℕ) (w : ℤ) (h : s ≠ t) :
    (A.seta t k w).a s = A.a s := by
  funext l; simp [h]

theorem spr_seta_a_eq (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) :
    (A.seta t k w).a t = Function.update (A.a t) k w := by
  funext l; simp [Function.update_apply]

theorem spr_setv_setv (A : ISt) (x : Fin NV) (a b : ℤ) : (A.setv x a).setv x b = A.setv x b := by
  simp [ISt.setv]

def sprQS (q : ℕ → ℤ) (t : ℕ) : Finset ℕ := (Finset.range t).image (fun j => (q j).toNat)

theorem spr_mem_QS (q : ℕ → ℤ) (t w : ℕ) : w ∈ sprQS q t ↔ ∃ j < t, (q j).toNat = w := by
  simp [sprQS]

theorem spr_QS_mono (q q' : ℕ → ℤ) (t t' : ℕ) (hq : ∀ j < t, q' j = q j) (ht : t ≤ t') :
    sprQS q t ⊆ sprQS q' t' := by
  intro w hw
  rw [spr_mem_QS] at hw ⊢
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, by omega, by rw [hq j hj]⟩

theorem spr_QS_push (q : ℕ → ℤ) (t w : ℕ) :
    sprQS (Function.update q t (w : ℤ)) (t + 1) = insert w (sprQS q t) := by
  ext x
  simp only [spr_mem_QS, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases e : j = t
    · subst e; left; simp
    · right; exact ⟨j, by omega, by simp [Function.update_apply, e]⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨t, by omega, by simp⟩
    · exact ⟨j, by omega, by simp [Function.update_apply, show j ≠ t by omega]⟩

theorem spr_QS_card (q : ℕ → ℤ) (t : ℕ) (hinj : ∀ j1 < t, ∀ j2 < t, q j1 = q j2 → j1 = j2)
    (hnn : ∀ j < t, 0 ≤ q j) : (sprQS q t).card = t := by
  unfold sprQS
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    apply hinj a ha b hb
    have h1 := hnn a ha; have h2 := hnn b hb
    simp only at hab
    omega

structure SprQ (G : IntegerInput) (r : ℕ) (q vis : ℕ → ℤ) (t : ℕ) : Prop where
  tpos : 0 < t
  tle : t ≤ G.n
  qlt : ∀ j < t, 0 ≤ q j ∧ (q j).toNat < G.n
  qinj : ∀ j1 < t, ∀ j2 < t, q j1 = q j2 → j1 = j2
  vis : ∀ w, vis w = if w ∈ sprQS q t then 1 else 0
  reach : ∀ w ∈ sprQS q t, PositiveReachable G.network r w
  q0 : q 0 = r

theorem SprQ.sub {G : IntegerInput} {r : ℕ} {q vis : ℕ → ℤ} {t : ℕ} (h : SprQ G r q vis t) :
    sprQS q t ⊆ Finset.range G.n := by
  intro w hw; rw [spr_mem_QS] at hw; obtain ⟨j, hj, rfl⟩ := hw
  exact Finset.mem_range.2 (h.qlt j hj).2

theorem SprQ.card {G : IntegerInput} {r : ℕ} {q vis : ℕ → ℤ} {t : ℕ} (h : SprQ G r q vis t) :
    (sprQS q t).card = t := spr_QS_card q t h.qinj (fun j hj => (h.qlt j hj).1)

theorem SprQ.push {G : IntegerInput} {r : ℕ} {q vis : ℕ → ℤ} {t : ℕ} (h : SprQ G r q vis t) (w : ℕ)
    (hw : w < G.n) (hn : w ∉ sprQS q t) (hre : PositiveReachable G.network r w) :
    SprQ G r (Function.update q t (w : ℤ)) (Function.update vis w 1) (t + 1) := by
  have hc : (insert w (sprQS q t)).card = t + 1 := by
    rw [Finset.card_insert_of_notMem hn, h.card]
  have hsub : insert w (sprQS q t) ⊆ Finset.range G.n := by
    intro x hx; rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_range.2 hw
    · exact h.sub hx
  have := Finset.card_le_card hsub
  simp only [Finset.card_range] at this
  refine ⟨by omega, by omega, fun j hj => ?_, fun j1 hj1 j2 hj2 e => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · by_cases e : j = t
    · subst e; simp; omega
    · simp [Function.update_apply, e]; exact h.qlt j (by omega)
  · by_cases e1 : j1 = t <;> by_cases e2 : j2 = t
    · omega
    · simp [Function.update_apply, e1, e2] at e
      exact absurd ((spr_mem_QS q t w).2 ⟨j2, by omega, by rw [← e]; simp⟩) hn
    · simp [Function.update_apply, e1, e2] at e
      exact absurd ((spr_mem_QS q t w).2 ⟨j1, by omega, by rw [e]; simp⟩) hn
    · simp [Function.update_apply, e1, e2] at e
      exact h.qinj j1 (by omega) j2 (by omega) e
  · simp only [spr_QS_push, Finset.mem_insert]
    by_cases e : x = w
    · subst e; simp
    · simp [Function.update_apply, e, h.vis x]
  · rw [spr_QS_push, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hre
    · exact h.reach x hx
  · simp [Function.update_apply, show (0 : ℕ) ≠ t by have := h.tpos; omega, h.q0]

theorem SprQ.init (G : IntegerInput) (r : ℕ) (hr : r < G.n) (q vis : ℕ → ℤ) (hq : q 0 = r)
    (hv : ∀ w, vis w = if w = r then 1 else 0) : SprQ G r q vis 1 := by
  have hQS : sprQS q 1 = {r} := by simp [sprQS, hq]
  refine ⟨by omega, by omega, fun j hj => ?_, fun j1 hj1 j2 hj2 _ => by omega, fun w => ?_,
    fun w hw => ?_, hq⟩
  · have : j = 0 := by omega
    subst this; rw [hq]; simp; omega
  · rw [hQS, hv w]; simp
  · rw [hQS, Finset.mem_singleton] at hw; subst hw; exact Relation.ReflTransGen.refl

def SprClos (G : IntegerInput) (q : ℕ → ℤ) (h t : ℕ) : Prop :=
  ∀ j < h, ∀ i < G.arcs.length, sprT G i = (q j).toNat → 0 < sprC G i → sprH G i ∈ sprQS q t

theorem SprClos.mono {G : IntegerInput} {q q' : ℕ → ℤ} {h t t' : ℕ} (hc : SprClos G q h t)
    (hq : ∀ j < t, q' j = q j) (ht : t ≤ t') (hh : h ≤ t) : SprClos G q' h t' := by
  intro j hj i hi e hcap
  rw [hq j (by omega)] at e
  exact spr_QS_mono q q' t t' hq ht (hc j hj i hi e hcap)

theorem spr_read_clamp (K : ℕ) (t : Fin NA) (rest : HS) (B : ISt) (j i : ℕ) (c : ℕ) (Q : ISt → Prop)
    (hj : B.v qJ = j) (hw : 100 + 32 * j + 32 ≤ K) (hv : (B.a t j).toNat = i) (hK : 2 ≤ K)
    (hr : IRuns K rest (B.setv qI i) c Q) :
    IRuns K (.seq (.aget qI t qJ) (.seq sprClamp rest)) B (30 + (7 + c)) Q := by
  refine IRuns.seq (IRuns.aget qI t qJ B (by rw [hj]; exact spr_iwin K j hw)) (fun B1 e1 => ?_)
  subst e1
  have hv' : (B.a t (B.v qJ).toNat).toNat = i := by rw [hj]; simpa using hv
  refine IRuns.seq (P1 := (· = B.setv qI (i : ℤ))) ?_ (fun B2 e2 => by subst e2; exact hr)
  unfold sprClamp
  refine (IRuns.ite (ca := cC 0) (cb := 0) (fun hc => ?_) (fun hc => ?_)).mono (by rw [cC_0]; omega)
    (fun _ h => h)
  · simp only [ISt.setv_v, if_true] at hc
    refine (IRuns.setc qI 0 _ (by simp)).mono (le_refl _) (fun B' e => ?_)
    rw [e, spr_setv_setv]
    have : i = 0 := by rw [← hv']; omega
    subst this; simp
  · simp only [ISt.setv_v, if_true] at hc
    refine (IRuns.skip _).mono (by omega) (fun B' e => ?_)
    rw [e]; congr 1; rw [← hv']; omega

def SprCsr (kf : ℕ → ℕ) (N Kk : ℕ) (st ord : Fin NA) (A : ISt) : Prop :=
  (∀ c ≤ Kk, A.a st c = csr_pre kf N c) ∧
    ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf N c)).map (fun j => (A.a ord j).toNat) =
      (List.range N).filter (fun i => kf i = c)

theorem spr_csr_get (kf : ℕ → ℕ) (N Kk : ℕ) (st ord : Fin NA) (A : ISt) (h : SprCsr kf N Kk st ord A)
    (c : ℕ) (hc : c < Kk) (k : ℕ) (hk : k < csr_cnt kf N c) :
    (A.a ord (csr_pre kf N c + k)).toNat = ((List.range N).filter (fun i => kf i = c)).getD k 0 := by
  rw [← h.2 c hc, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem spr_csr_mem (kf : ℕ → ℕ) (N c k : ℕ) (hk : k < csr_cnt kf N c) :
    ((List.range N).filter (fun i => kf i = c)).getD k 0 < N ∧
      kf (((List.range N).filter (fun i => kf i = c)).getD k 0) = c := by
  have hk' : k < ((List.range N).filter (fun i => kf i = c)).length := hk
  rw [List.getD_eq_getElem _ _ hk']
  have := List.getElem_mem hk'
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
  exact this

theorem spr_csr_end (kf : ℕ → ℕ) (N c : ℕ) : csr_pre kf N c + csr_cnt kf N c ≤ N := by
  rw [← csr_pre_succ]; exact csr_pre_le kf N (c + 1)

theorem spr_csr (K : ℕ) (key st ord tmp : Fin NA) (vn vk : Fin NV) (hvn : 8 ≤ vn.val) (hvk : 8 ≤ vk.val)
    (A : ISt) (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hKk : A.v vk = Kk) (hone : A.v tvONE = 1)
    (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk) (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K)
    (hks : key ≠ st) (hko : key ≠ ord) (hkt : key ≠ tmp) (hst : st ≠ tmp) (hso : st ≠ ord)
    (hot : ord ≠ tmp) :
    IRuns K (csrProg key st ord tmp vn vk) A (300 * (N + Kk) + 100)
      (fun B => csr_fr st ord tmp A B ∧ SprCsr kf N Kk st ord B) := by
  refine (csr_main K key st ord tmp vn vk hvn hvk A N Kk kf hN hKk hone hkey hroom hks hko hkt hst hso
    hot).mono (by rw [cC_0]; ring_nf; omega) (fun B hB => ⟨hB.1, hB.2.1, hB.2.2⟩)

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_bfs_arc (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hK : SprK G K) (B : ISt)
    (i0 t j je : ℕ) (hi0 : i0 < G.arcs.length) (hj : j < je) (hje : je ≤ G.arcs.length)
    (hvi : B.v qI = i0) (hone : B.v tvONE = 1) (hH : B.a bIH i0 = sprH G i0)
    (hC : B.a bIC i0 = sprC G i0) (hQ : SprQ G r (B.a bQ) (B.a bVis) t) (hT : B.v qT = t)
    (hJ : B.v qJ = j) (hJE : B.v qJE = je)
    (hre : 0 < sprC G i0 → PositiveReachable G.network r (sprH G i0)) :
    IRuns K sprBfsIn2 B 400 (fun B' => ∃ t' : ℕ, sprFr [qW, qZ, qY, qX, qT, qJ, qCI] [bVis, bQ] B B' ∧
      B'.v qT = t' ∧ B'.v qJ = j + 1 ∧ B'.v qCI = (j + 1 : ℕ) - (je : ℤ) ∧ t ≤ t' ∧
      (∀ j' < t, B'.a bQ j' = B.a bQ j') ∧ SprQ G r (B'.a bQ) (B'.a bVis) t' ∧
      (0 < sprC G i0 → sprH G i0 ∈ sprQS (B'.a bQ) t')) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hHn := spr_H_lt G hG i0 hi0
  have hCt := spr_C_le G i0 hi0
  have htn := hQ.tle
  have hvis := hQ.vis
  have hw1 := spr_iwin K i0 (by omega)
  have hw2 := spr_iwin K (sprH G i0) (by omega)
  have hw3 := spr_iwin K t (by omega)
  apply spr_wp_runs _ _ _ _ spr_U_bfsin
  simp only [wp, sprBfsIn2, sprPush, seqs]
  simp only [qI, qW, qZ, qY, qX, qT, qJ, qJE, qCI, tvONE, bIH, bIC, bVis, bQ] at hvi hone hH hC hT hJ hJE hvis hQ ⊢
  by_cases hp : sprH G i0 ∉ sprQS (B.a 7) t ∧ 0 < sprC G i0
  · obtain ⟨hn, hc⟩ := hp
    have hc' : (0 : ℤ) < (sprC G i0 : ℤ) := by exact_mod_cast hc
    simp [hvi, hone, hH, hC, hT, hJ, hJE, hvis, hn, hc, hc.ne', hw1, hw2, hw3]
    have hq7 : ∀ X : ISt, ((X.seta 6 (sprH G i0) 1).seta 7 t (sprH G i0 : ℤ)).a 7 =
        Function.update (X.a 7) t (sprH G i0 : ℤ) := fun X => by
      rw [spr_seta_a_eq, spr_seta_a_ne _ _ _ _ _ (by decide)]
    have hq6 : ∀ X : ISt, ((X.seta 6 (sprH G i0) 1).seta 7 t (sprH G i0 : ℤ)).a 6 =
        Function.update (X.a 6) (sprH G i0) 1 := fun X => by
      rw [spr_seta_a_ne _ _ _ _ _ (by decide), spr_seta_a_eq]
    simp only [hq7, hq6, ISt.setv_a]
    have hQ' := hQ.push (sprH G i0) hHn hn (hre hc)
    and_intros
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | (repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
         exact sprFr_refl _ _ _)
      | skip
    refine ⟨t + 1, by push_cast; ring, by omega, fun j' hj' e => by omega, hQ', ?_⟩
    rw [spr_QS_push]; exact Finset.mem_insert_self _ _
  · have hcase : sprH G i0 ∈ sprQS (B.a 7) t ∨ sprC G i0 = 0 := by
      by_cases hin : sprH G i0 ∈ sprQS (B.a 7) t
      · exact Or.inl hin
      · right; by_contra h'; exact hp ⟨hin, by omega⟩
    rcases hcase with hin | hc0
    · simp [hvi, hone, hH, hC, hT, hJ, hJE, hvis, hin, hw1, hw2, hw3]
      and_intros
      all_goals first
        | omega
        | (rw [abs_le]; constructor <;> omega)
        | (repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
           exact sprFr_refl _ _ _)
        | skip
    · simp [hvi, hone, hH, hC, hT, hJ, hJE, hvis, hc0, hw1, hw2, hw3]
      and_intros
      all_goals first
        | omega
        | (rw [abs_le]; constructor <;> omega)
        | (repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
           exact sprFr_refl _ _ _)
        | skip

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def sprVB : List (Fin NV) := [qI, qW, qZ, qY, qX, qT, qH, qU, qJ, qJE, qCI, qCO]

structure SprS0 (G : IntegerInput) (r : ℕ) (S : ISt) : Prop where
  base : SprBase G r S
  csr : SprCsr (sprT G) G.arcs.length G.n bS1 bO1 S

def sprDeg (G : IntegerInput) (u : ℕ) : ℕ := csr_cnt (sprT G) G.arcs.length u
def sprPre (G : IntegerInput) (u : ℕ) : ℕ := csr_pre (sprT G) G.arcs.length u
def sprBu (G : IntegerInput) (u : ℕ) : List ℕ :=
  (List.range G.arcs.length).filter (fun i => sprT G i = u)

def SprIn (G : IntegerInput) (r : ℕ) (S : ISt) (h u t0 : ℕ) (q0 : ℕ → ℤ) (k : ℕ) (B : ISt) : Prop :=
  ∃ t : ℕ, sprFr sprVB [bVis, bQ] S B ∧ B.v qT = t ∧ B.v qH = h ∧ B.v qU = u ∧
    B.v qJ = (sprPre G u + k : ℕ) ∧ B.v qJE = (sprPre G u + sprDeg G u : ℕ) ∧
    B.v qCI = (k : ℤ) - (sprDeg G u : ℤ) ∧
    t0 ≤ t ∧ (∀ j < t0, B.a bQ j = q0 j) ∧ SprQ G r (B.a bQ) (B.a bVis) t ∧
    SprClos G (B.a bQ) h t ∧
    ∀ k' < k, 0 < sprC G ((sprBu G u).getD k' 0) → sprH G ((sprBu G u).getD k' 0) ∈ sprQS (B.a bQ) t

theorem spr_bfs_step (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hK : SprK G K) (S : ISt)
    (hS : SprS0 G r S) (h u t0 : ℕ) (q0 : ℕ → ℤ) (hu : u < G.n) (hh : h < t0)
    (hq0 : (q0 h).toNat = u) (k : ℕ) (hk : k < sprDeg G u) (B : ISt)
    (hB : SprIn G r S h u t0 q0 k B) :
    IRuns K sprBfsIn B (30 + (7 + 400)) (SprIn G r S h u t0 q0 (k + 1)) := by
  obtain ⟨t, hf, hT, hH, hU, hJ, hJE, hCI, ht0, hq, hQ, hcl, hpart⟩ := hB
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  set i0 := (sprBu G u).getD k 0 with hi0
  obtain ⟨hi0m, hti0⟩ : i0 < G.arcs.length ∧ sprT G i0 = u :=
    spr_csr_mem (sprT G) G.arcs.length u k hk
  have hend := spr_csr_end (sprT G) G.arcs.length u
  have hord : (B.a bO1 (sprPre G u + k)).toNat = i0 := by
    rw [hf.fa bO1 (by decide)]
    exact spr_csr_get (sprT G) G.arcs.length G.n bS1 bO1 S hS.csr u hu k hk
  have hbase := hS.base.fr hf (by decide) (by decide)
  obtain ⟨hHa, hCa⟩ := (hbase.harcs i0 hi0m).2
  have hdeg : sprDeg G u = csr_cnt (sprT G) G.arcs.length u := rfl
  have hpre : sprPre G u = csr_pre (sprT G) G.arcs.length u := rfl
  have huQ : u ∈ sprQS (B.a bQ) t := by
    rw [spr_mem_QS]; exact ⟨h, by omega, by rw [hq h hh]; exact hq0⟩
  refine spr_read_clamp K bO1 sprBfsIn2 B (sprPre G u + k) i0 400 _ hJ (by omega) hord (by omega) ?_
  have hA := spr_bfs_arc K G hG r hK (B.setv qI i0) i0 t (sprPre G u + k) (sprPre G u + sprDeg G u)
    hi0m (by omega) (by omega) (by simp) (by simp [hbase.hone, show tvONE ≠ qI by decide]) (by simp [hHa]) (by simp [hCa])
    (by simpa using hQ) (by simp [hT, show qT ≠ qI by decide]) (by simp [hJ, show qJ ≠ qI by decide])
    (by simp [hJE, show qJE ≠ qI by decide])
    (fun hc => spr_reach_step G r i0 hi0m (by rw [hti0]; exact hQ.reach u huQ) hc)
  refine hA.mono (le_refl _) (fun B' hB' => ?_)
  obtain ⟨t', hf', hT', hJ', hCI', htt, hq', hQ', hnew⟩ := hB'
  have hf1 : sprFr sprVB [bVis, bQ] S (B.setv qI i0) := sprFr_setv _ _ (by decide) hf
  have hf2 : sprFr sprVB [bVis, bQ] S B' :=
    sprFr_trans hf1 (sprFr_mono hf' (by decide) (fun _ h => h))
  have hqB : ∀ j' < t, B'.a bQ j' = B.a bQ j' := fun j' hj' => by rw [hq' j' hj']; simp
  have hsub : sprQS (B.a bQ) t ⊆ sprQS (B'.a bQ) t' := spr_QS_mono _ _ t t' hqB htt
  refine ⟨t', hf2, hT', ?_, ?_, ?_, ?_, ?_, by omega, fun j hj => ?_, hQ', ?_, fun k' hk' => ?_⟩
  · rw [hf'.fv qH (by decide)]; simp [hH, show qH ≠ qI by decide]
  · rw [hf'.fv qU (by decide)]; simp [hU, show qU ≠ qI by decide]
  · rw [hJ']; push_cast; ring
  · rw [hf'.fv qJE (by decide)]; simp [hJE, show qJE ≠ qI by decide]
  · rw [hCI']; push_cast; ring
  · rw [hqB j (by omega)]; exact hq j hj
  · exact hcl.mono hqB htt (by omega)
  · by_cases e : k' = k
    · subst e; exact hnew
    · intro hc; exact hsub (hpart k' (by omega) hc)

theorem spr_bfs_inner (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hK : SprK G K) (S : ISt)
    (hS : SprS0 G r S) (h u t0 : ℕ) (q0 : ℕ → ℤ) (hu : u < G.n) (hh : h < t0)
    (hq0 : (q0 h).toNat = u) (B : ISt) (hB : SprIn G r S h u t0 q0 0 B) :
    IRuns K (.loop qCI sprBfsIn) B (sprDeg G u * (437 + 5) + 5) (SprIn G r S h u t0 q0 (sprDeg G u)) :=
  iloop_count' qCI sprBfsIn (sprDeg G u) 437 (SprIn G r S h u t0 q0)
    (fun k B _ hB => by obtain ⟨t, _, _, _, _, _, _, hCI, _⟩ := hB; exact hCI)
    (fun k hk B hB => spr_bfs_step K G hG r hK S hS h u t0 q0 hu hh hq0 k hk B hB) B hB

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

def SprOut (G : IntegerInput) (r : ℕ) (S B : ISt) : Prop :=
  ∃ t h : ℕ, sprFr sprVB [bVis, bQ] S B ∧ B.v qT = t ∧ B.v qH = h ∧ B.v qCO = (h : ℤ) - t ∧ h ≤ t ∧
    SprQ G r (B.a bQ) (B.a bVis) t ∧ SprClos G (B.a bQ) h t

def sprMu (G : IntegerInput) (B : ISt) : ℕ :=
  500 * ((G.n - (B.v qH).toNat) + (G.arcs.length -
    ∑ j ∈ Finset.range (B.v qH).toNat, sprDeg G ((B.a bQ j).toNat)))

theorem spr_U_pre : sprU sprBfsPre ≤ 150 := by decide
theorem spr_U_post : sprU sprBfsPost ≤ 2 := by decide

theorem spr_run3' {K : ℕ} (pre mid post : HS) (A : ISt) (cp c cq : ℕ) (Q : ISt → Prop)
    (hp : sprU pre ≤ cp) (hq : sprU post ≤ cq)
    (h : wp K pre (fun B => IRuns K mid B c (fun C => wp K post Q C)) A) :
    IRuns K (.seq pre (.seq mid post)) A (cp + c + cq) Q :=
  (spr_run3 pre mid post A c Q h).mono (by omega) (fun _ h => h)

theorem spr_deg_sum (G : IntegerInput) (r : ℕ) (q vis : ℕ → ℤ) (t h : ℕ) (hQ : SprQ G r q vis t)
    (ht : h ≤ t) : ∑ j ∈ Finset.range h, sprDeg G ((q j).toNat) ≤ G.arcs.length := by
  apply spr_sum_image_le (sprT G) G.arcs.length h (fun j => (q j).toNat)
  intro j1 h1 j2 h2 e
  have a := (hQ.qlt j1 (by omega)).1; have b := (hQ.qlt j2 (by omega)).1
  exact hQ.qinj j1 (by omega) j2 (by omega) (by have e' : (q j1).toNat = (q j2).toNat := e; omega)

theorem spr_bfs_outer_step (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hK : SprK G K) (S : ISt)
    (hS : SprS0 G r S) (B : ISt) (hB : SprOut G r S B) (hc : B.v qCO < 0) :
    ∃ k, IRuns K sprBfsOut B k (fun B' => SprOut G r S B' ∧ sprMu G B' + k + 5 ≤ sprMu G B) := by
  obtain ⟨t, h, hf, hT, hH, hCO, hht, hQ, hcl⟩ := hB
  have hlt : h < t := by rw [hCO] at hc; omega
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hbase := hS.base.fr hf (by decide) (by decide)
  obtain ⟨hq0nn, hult⟩ := hQ.qlt h hlt
  set u := (B.a bQ h).toNat with hu
  have hqh : B.a bQ h = (u : ℤ) := by omega
  have hst : ∀ c ≤ G.n, B.a bS1 c = csr_pre (sprT G) G.arcs.length c := by
    intro c hc; rw [hf.fa bS1 (by decide)]; exact hS.csr.1 c hc
  have hst1 := hst u (by omega)
  have hst2 := hst (u + 1) (by omega)
  rw [csr_pre_succ] at hst2
  have hend := spr_csr_end (sprT G) G.arcs.length u
  have hsum := spr_deg_sum G r _ _ t (h + 1) hQ (by omega)
  rw [Finset.sum_range_succ] at hsum
  refine ⟨150 + (sprDeg G u * (437 + 5) + 5) + 2, ?_⟩
  apply spr_run3' _ _ _ _ _ _ _ _ spr_U_pre spr_U_post
  have hone := hbase.hone
  have htn := hQ.tle
  have hw1 := spr_iwin K h (by omega)
  have hw2 := spr_iwin K u (by omega)
  have hw3 := spr_iwin K (u + 1) (by omega)
  simp only [wp, sprBfsPre, seqs]
  simp only [qU, qH, qJ, qJE, qX, qCI, tvONE, bQ, bS1] at hH hqh hst1 hst2 hone ⊢
  simp [hH, hqh, hst1, hst2, hone, hw1, hw2]
  and_intros
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | (push_cast at hw3; exact hw3)
    | skip
  refine (spr_bfs_inner K G hG r hK S hS h u t (B.a bQ) hult hlt rfl _ ?_).mono (by norm_num)
    (fun C hC => ?_)
  · refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _, fun j _ => by simp, by simpa using hQ,
      by simpa using hcl, fun k' hk' => absurd hk' (by omega)⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact hf
    · simp [qT]; exact hT
    · simp [qH]; exact hH
    · simp [qU]
    · simp [qJ, sprPre]
    · simp [qJE, sprPre, sprDeg]
    · simp [qCI, sprDeg]
  · obtain ⟨t', hf', hT', hH', hU', hJ', hJE', hCI', ht', hq', hQ', hcl', hpart'⟩ := hC
    have hsum' : ∑ j ∈ Finset.range (h + 1), sprDeg G ((C.a bQ j).toNat) =
        ∑ j ∈ Finset.range h, sprDeg G ((B.a bQ j).toNat) + sprDeg G u := by
      rw [Finset.sum_range_succ, hq' h hlt]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj; rw [hq' j (by simp at hj; omega)]
    have htn' := hQ'.tle
    have hclos : SprClos G (C.a bQ) (h + 1) t' := by
      intro j hj i hi e hcap
      by_cases ejh : j = h
      · subst ejh
        rw [hq' j hlt] at e
        have hmem : i ∈ sprBu G u := by
          simp only [sprBu, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, e⟩
        obtain ⟨k', hk', hget⟩ := List.getElem_of_mem hmem
        have hg : (sprBu G u).getD k' 0 = i := by rw [List.getD_eq_getElem _ _ hk', hget]
        have := hpart' k' (by simpa [sprDeg, sprBu, csr_cnt] using hk')
        rw [hg] at this; exact this hcap
      · exact hcl' j (by omega) i hi e hcap
    have hone' : C.v tvONE = 1 := by rw [hf'.fv tvONE (by decide)]; exact (hS.base.hone)
    simp only [wp, sprBfsPost, seqs]
    simp only [qH, qCO, qT, tvONE] at hH' hT' hone' ⊢
    simp [hH', hT', hone']
    refine ⟨by rw [abs_le]; constructor <;> omega, by rw [abs_le]; constructor <;> omega,
      ⟨t', h + 1, ?_, by simp [qT]; exact hT', by simp [qH], by simp [qCO, hT'], by omega,
        by simpa using hQ', by simpa using hclos⟩, ?_⟩
    · repeat (apply sprFr_setv _ _ (by decide))
      exact hf'
    · unfold sprMu
      simp only [ISt.setv_v, ISt.setv_a, hH, qH]
      simp
      rw [hsum']
      rw [← hu] at hsum
      omega

end ChenCapacityTerminals.Exact.SPI

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_U_binit : sprU sprBfsInit ≤ 100 := by decide

theorem spr_bfs (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (S : ISt) (hS : SprS0 G r S) (hvis : ∀ w, S.a bVis w = 0) :
    IRuns K sprBfs S (100 + (500 * (G.n + G.arcs.length) + 5)) (fun B => ∃ t : ℕ,
      sprFr sprVB [bVis, bQ] S B ∧ B.v qT = t ∧ SprQ G r (B.a bQ) (B.a bVis) t ∧
      SprClos G (B.a bQ) t t) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  have hR := hS.base.hr
  have hone := hS.base.hone
  have hw := spr_iwin K r (by omega)
  have hw0 := spr_iwin K 0 (by omega)
  refine (spr_run2 sprBfsInit (.loop qCO sprBfsOut) S (500 * (G.n + G.arcs.length) + 5) _ ?_).mono (by have := spr_U_binit; omega)
    (fun _ h => h)
  simp only [wp, sprBfsInit, seqs]
  simp only [qX, qR, qT, qH, qCO, tvONE, bQ, bVis] at hR hone hvis ⊢
  simp [hR, hone, hw, hw0]
  refine ⟨by omega, by omega, ?_⟩
  have hpot := iloop_pot (K := K) qCO sprBfsOut (SprOut G r S) (sprMu G)
    (fun B hB hc => spr_bfs_outer_step K G hG r hK S hS B hB hc)
  refine (hpot _ ?_).mono ?_ (fun B hB => ?_)
  · refine ⟨1, 0, ?_, by simp [qT], by simp [qH], by simp [qCO], by omega, ?_, ?_⟩
    · repeat (first | apply sprFr_setv _ _ (by decide) | apply sprFr_seta _ _ _ (by decide))
      exact sprFr_refl _ _ _
    · apply SprQ.init G r hr
      · simp [bQ]
      · intro w; simp [bVis, hvis]
    · intro j hj; omega
  · simp [sprMu, qH]
  · obtain ⟨⟨t, h, hf, hT, hH, hCO, hht, hQ, hcl⟩, hnc⟩ := hB
    have : h = t := by rw [hCO] at hnc; omega
    subst this
    exact ⟨hf, h, hT, hQ, hcl⟩

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_U_unb : sprU (seqs [.add qX qL0 qI, .aget qY bVis qI, .sub qY tvONE qY, .eset qX qY]) ≤ 40 := by
  decide

theorem spr_unreach (K : ℕ) (G : IntegerInput) (hK : SprK G K) (A : ISt) (QS : Finset ℕ)
    (hn : A.v qN = G.n) (hone : A.v tvONE = 1) (hl0 : A.v qL0 = 3 + 3 * G.arcs.length)
    (hvis : ∀ w, A.a bVis w = if w ∈ QS then 1 else 0) :
    IRuns K sprUnreach A (cC 1 + (G.n * (40 + 7) + 10)) (fun B => B.v gL = 1 ∧ B.v gFP = A.v gFP ∧
      ∀ v < G.n, B.e (3 + 3 * G.arcs.length + v) = if v ∈ QS then 0 else 1) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  unfold sprS5 at hl1 hl2 hl4
  unfold sprUnreach
  refine IRuns.seq (P1 := (· = A.setv gL 1)) (IRuns.setc gL 1 A (by simp; omega)) (fun A1 e1 => ?_)
  subst e1
  refine (ifor_runs_le qI qC qN tvONE (by decide) (by decide) (by decide) _ G.n 40
    (fun k B => (B.v gL = 1 ∧ B.v gFP = A.v gFP ∧ B.v qL0 = A.v qL0 ∧ B.v tvONE = 1 ∧
      B.a bVis = A.a bVis) ∧ ∀ v < k, B.e (3 + 3 * G.arcs.length + v) = if v ∈ QS then 0 else 1)
    (A.setv gL 1) (by simp [hn, show qN ≠ gL by decide]) (by simp [hone, show tvONE ≠ gL by decide])
    (by decide) (by decide) (show G.n + 1 ≤ K by omega) ?_ ?_ ?_).mono (le_refl _)
    (fun B h => ⟨h.1.1, h.1.2.1, h.2⟩)
  · intro k B w h
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h
    refine ⟨⟨⟨?_, ?_, ?_, ?_, a5⟩, a6⟩, ⟨⟨?_, ?_, ?_, ?_, a5⟩, a6⟩⟩ <;>
      rw [ISt.setv_v, if_neg (by decide)] <;> assumption
  · refine ⟨⟨by simp, by simp [show gFP ≠ gL by decide], by simp [show qL0 ≠ gL by decide],
      by simp [hone, show tvONE ≠ gL by decide], by simp⟩, fun v hv => absurd hv (by omega)⟩
  · intro k hk B hI hi hc ho
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hI
    rw [hl0] at h3
    have hv := hvis k
    rw [← h5] at hv
    apply spr_wp_runs _ _ _ _ spr_U_unb
    simp only [wp, seqs]
    have hl0' := hl0
    simp only [qX, qL0, qI, qY, bVis, tvONE, qC, gL, gFP] at h1 h2 h3 h4 h5 hi hc hv ho hl0' ⊢
    have hw := spr_iwin K k (by omega)
    have hnat : ((3 : ℤ) + 3 * (G.arcs.length : ℤ) + (k : ℤ)).toNat = 3 + 3 * G.arcs.length + k := by
      omega
    by_cases hk' : k ∈ QS
    · simp [h1, h2, h3, h4, hi, hc, hv, hk', hw, h5, hl0', hnat]
      and_intros
      all_goals first
        | omega
        | (rw [abs_le]; constructor <;> omega)
        | (intro v hv'
           by_cases e : v = k
           · subst e; simp [hk']
           · simp [e, h6 v (by omega)])
        | skip
    · simp [h1, h2, h3, h4, hi, hc, hv, hk', hw, h5, hl0', hnat]
      and_intros
      all_goals first
        | omega
        | (rw [abs_le]; constructor <;> omega)
        | (intro v hv'
           by_cases e : v = k
           · subst e; simp [hk']
           · simp [e, h6 v (by omega)])
        | skip

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_co_test (K : ℕ) (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (hK : SprK G K)
    (B : ISt) (i0 v : ℕ) (hi0 : i0 < G.arcs.length) (hv : v < G.n) (hvi : B.v qI = i0)
    (hV : B.v qV = v) (hR : B.v qR = r) (hT : B.a bIT i0 = sprT G i0) (hC : B.a bIC i0 = sprC G i0) :
    IRuns K sprCoTest B 200 (fun B1 => sprFr [qU, qZ, qX, qY] [] B B1 ∧ B1.v qU = sprT G i0 ∧
      B1.v qZ = sprC G i0 ∧ (B1.v qX < 0 ↔ sprKeep r v (G.arcs.getD i0 default))) := by
  obtain ⟨hl1, hl2, hl4⟩ := spr_K_lin G K hK
  have hK5 := hK
  unfold SprK at hK5
  unfold sprS5 at hl1 hl2 hl4 hK5
  have hTn := spr_T_lt G hG i0 hi0
  have hCt := spr_C_le G i0 hi0
  set S5 := G.n + G.arcs.length + tcap G + 2 with hS5
  have b1 : |((sprT G i0 : ℤ) - v)| ≤ (S5 : ℕ) := by rw [abs_le]; constructor <;> omega
  have b2 : |((v : ℤ) - r)| ≤ (S5 : ℕ) := by rw [abs_le]; constructor <;> omega
  have b3 : |((sprC G i0 : ℤ))| ≤ (S5 : ℕ) := by rw [abs_le]; constructor <;> omega
  have c1 := spr_abs_mul _ _ _ _ b1 b1
  have c2 := spr_abs_mul _ _ _ _ b2 b2
  have c3 := spr_abs_mul _ _ _ _ c1 c2
  have c4 := spr_abs_mul _ _ _ _ c3 b3
  have p2 : S5 * S5 ≤ K := by nlinarith
  have p4 : S5 * S5 * (S5 * S5) ≤ K := by nlinarith
  have p5 : S5 * S5 * (S5 * S5) * S5 ≤ K := by nlinarith
  have hw := spr_iwin K i0 (by omega)
  apply spr_wp_runs _ _ _ _ spr_U_cotest
  simp only [wp, sprCoTest, seqs]
  simp only [qU, qZ, qX, qY, qI, qV, qR, bIT, bIC] at hvi hV hR hT hC ⊢
  simp (config := {decide := true}) only [ISt.setv_v, ISt.setv_a, ISt.setv_e, ↓reduceIte, hvi, hV, hR,
    Int.toNat_natCast, hT, hC]
  have kS : ((S5 : ℕ) : ℤ) ≤ K := by exact_mod_cast (show S5 ≤ K by omega)
  have k2 : (((S5 * S5 : ℕ)) : ℤ) ≤ K := by exact_mod_cast p2
  have k4 : (((S5 * S5 * (S5 * S5) : ℕ)) : ℤ) ≤ K := by exact_mod_cast p4
  have k5 : (((S5 * S5 * (S5 * S5) * S5 : ℕ)) : ℤ) ≤ K := by exact_mod_cast p5
  refine ⟨hw, hw, b1.trans kS, c1.trans k2, b2.trans kS, c2.trans k2, c3.trans k4, c4.trans k5,
    by simp, by rw [zero_sub, abs_neg]; exact c4.trans k5, ?_, trivial, trivial, ?_⟩
  · repeat (apply sprFr_setv _ _ (by decide))
    exact sprFr_refl _ _ _
  · have := spr_keep_test (sprC G i0) (sprT G i0) v r
    unfold sprKeep
    rw [show (0 : ℤ) - ((sprT G i0 : ℤ) - v) * ((sprT G i0 : ℤ) - v) * (((v : ℤ) - r) * ((v : ℤ) - r)) *
      (sprC G i0 : ℤ) = -((sprC G i0 : ℤ) * (((sprT G i0 : ℤ) - v) * ((sprT G i0 : ℤ) - v)) *
      (((v : ℤ) - r) * ((v : ℤ) - r))) by ring]
    exact this

end ChenCapacityTerminals.Exact.SPI


end


