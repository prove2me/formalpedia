-- Prove2me | Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
-- name    : TwoOptAllExp_TSP_OA_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:52.782369+00:00
-- url     : https://prove2.me/theorems/707c0757-ae4c-51b8-bb73-6c6d6c102089
-- title:
--   Basic lemmas on the graph $, its tours and 2-swaps
-- statement:
--   Basic facts about the graph $G_n$ of §4.1 and about tours, used throughout the formalization of §4.
--
--   1. **Vertices and edges.** A named point is a vertex of $G_n$ exactly when it satisfies the index constraints of the construction, so $G_n$ has $13n-3$ vertices for $n\ge1$. Two vertices are adjacent iff the explicit table `wtP` lists an edge between them, and the weight of every edge is the table value. All edge weights are at most the maximal weight of $G_n$.
--   2. **Edge sets as raw pairs.** Every edge set of $G_n$ maps injectively, and preserving cardinality, onto a set of unordered pairs of named points (`raw`). A set of named pairs whose points are all vertices lifts back. In particular, the raw edge set of the tour `tourOf n s` built from a state assignment $s$ is the explicit edge list `stateEdges n s`.
--   3. **Tours.** Let $H$ be a Hamiltonian cycle in a finite graph $G$. Then $H\subseteq E(G)$, every vertex lies on exactly two edges of $H$, and $|H|=|V|$. Moreover, every nonempty proper vertex set is crossed by an even and positive number of edges of $H$. Conversely, a set of edges of $G$ in which every vertex has degree $2$ and which connects all vertices is a Hamiltonian cycle.
--   4. **2-swaps.** For edge sets $\tau,\sigma$ with $|\tau|=|\sigma|$, $\sigma$ arises from $\tau$ by a $2$-swap iff $|\tau\setminus\sigma|\le 2$.
--
--   These lemmas let the structural results on $G_n$ (Lemma 11, Lemma 12, the tour/state correspondence) be phrased through the explicit edge table.
--
--   **Formalization Note** The lemmas are proved inside this definition file, so that later theorems can import them directly. All statements are in the namespace `TwoOptAllExp.TSP`.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the Traveling Salesman Problem and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §2.2 (tours, k-swaps) and §4.1 (graph G_n, Table 4), pp. 7, 13-15

import Mathlib
import Definitions.hex_09.hex_58.Def_TwoOptAllExp_TSP_OA_Wt
namespace TwoOptAllExp.TSP
open Pt
theorem mem_vertices_iff {n : ℕ} {p : Pt} : p ∈ vertices n ↔ IsVertex n p = true := by
  obtain ⟨k, i⟩ := p
  cases k <;> simp [vertices, IsVertex, allKinds] <;> omega
theorem bas_c1 (n : ℕ) : ((Finset.range (n + 1)).filter (fun i => i < n)).card = n := by
  have : (Finset.range (n + 1)).filter (fun i => i < n) = Finset.range n := by
    ext i; simp; try omega
  rw [this, Finset.card_range]
theorem bas_c2 (n : ℕ) : ((Finset.range (n + 1)).filter (fun i => i ≤ n)).card = n + 1 := by
  have : (Finset.range (n + 1)).filter (fun i => i ≤ n) = Finset.range (n + 1) := by
    ext i; simp; try omega
  rw [this, Finset.card_range]
theorem bas_c3 (n : ℕ) : ((Finset.range (n + 1)).filter (fun i => 1 ≤ i ∧ i < n)).card = n - 1 := by
  have : (Finset.range (n + 1)).filter (fun i => 1 ≤ i ∧ i < n) = Finset.Ico 1 n := by
    ext i; simp; try omega
  rw [this, Nat.card_Ico]
theorem card_Vtx (n : ℕ) (hn : 1 ≤ n) : Fintype.card (Vtx n) = 13 * n - 3 := by
  rw [Fintype.card_coe, vertices, Finset.card_filter, Finset.sum_product]
  simp only [allKinds]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [IsVertex, decide_eq_true_eq, ← Finset.card_filter, bas_c1, bas_c2, bas_c3]
  omega
theorem bas_wtO_disj (n : ℕ) (u v : Pt) : wtO n u v = none ∨ wtO n v u = none := by
  obtain ⟨k1, i⟩ := u
  obtain ⟨k2, j⟩ := v
  cases k1 <;> cases k2 <;> simp only [wtO] <;> (try split_ifs) <;> simp_all <;> omega
theorem wtP_comm (n : ℕ) (u v : Pt) : wtP n u v = wtP n v u := by
  unfold wtP
  rcases bas_wtO_disj n u v with h | h <;> simp [h]
theorem bas_wtO_isVertex {n : ℕ} (hn : 1 ≤ n) {u v : Pt} {w : ℕ} (h : wtO n u v = some w) :
    IsVertex n u = true ∧ IsVertex n v = true := by
  obtain ⟨k1, i⟩ := u
  obtain ⟨k2, j⟩ := v
  cases k1 <;> cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp_all [IsVertex] <;> omega
theorem wtP_isVertex {n : ℕ} (hn : 1 ≤ n) {u v : Pt} {w : ℕ} (h : wtP n u v = some w) :
    IsVertex n u = true ∧ IsVertex n v = true := by
  unfold wtP at h
  cases h1 : wtO n u v with
  | some a => rw [h1] at h; simp at h; subst h; exact bas_wtO_isVertex hn h1
  | none =>
    rw [h1] at h; simp at h
    exact (bas_wtO_isVertex hn h).symm
theorem bas_mem_edgeList {n : ℕ} {t : WEdge} :
    t ∈ edgeList n ↔ t ∈ interfaceEdges 0 ∨ t ∈ edgesF0 n ∨
      (∃ k, k + 1 < n ∧ t ∈ edgesInterior n (k + 1)) ∨ t ∈ edgesFn n := by
  simp only [edgeList, List.mem_append, List.mem_flatMap, List.mem_range']
  constructor
  · rintro (((h | h) | ⟨i, ⟨j, hj, rfl⟩, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, by simpa [add_comm] using h⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | ⟨k, hk, h⟩ | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨k + 1, ⟨k, by omega, by ring⟩, h⟩)
    · exact Or.inr h
theorem bas_wtP_of_mem {n : ℕ} (hn : 1 ≤ n) {t : WEdge} (ht : t ∈ edgeList n) :
    wtP n t.1 t.2.1 = some t.2.2 := by
  rw [bas_mem_edgeList] at ht
  rcases ht with h | h | ⟨k, hk, h⟩ | h
  · simp [interfaceEdges, pathTwo] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [wtP, wtO] <;> omega
  · simp [edgesF0] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wtP, wtO] <;> omega
  · simp [edgesInterior, interfaceEdges, pathTwo, edgesUpper, edgesLower] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wtP, wtO, bW, cW] <;> (try omega) <;> (split_ifs <;> first | rfl | (exfalso; omega))
  · simp [edgesFn] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [wtP, wtO] <;> (try omega) <;> (split_ifs <;> first | rfl | (exfalso; omega))
theorem bas_mem_edgeList' {n : ℕ} {t : WEdge} :
    t ∈ edgeList n ↔ t ∈ interfaceEdges 0 ∨ t ∈ edgesF0 n ∨
      (∃ i, 1 ≤ i ∧ i < n ∧ t ∈ edgesInterior n i) ∨ t ∈ edgesFn n := by
  simp only [edgeList, List.mem_append, List.mem_flatMap, List.mem_range']
  constructor
  · rintro (((h | h) | ⟨i, ⟨j, hj, rfl⟩, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨1 + j, by omega, by omega, by simpa using h⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | ⟨i, hi1, hi2, h⟩ | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨i, ⟨i - 1, by omega, by omega⟩, h⟩)
    · exact Or.inr h
theorem bas_mem_of_wtO_A {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.A, i) v = some w) :
    ((Kind.A, i), v, w) ∈ edgeList n ∨ (v, (Kind.A, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_A2 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.A2, i) v = some w) :
    ((Kind.A2, i), v, w) ∈ edgeList n ∨ (v, (Kind.A2, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_A1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.A1, i) v = some w) :
    ((Kind.A1, i), v, w) ∈ edgeList n ∨ (v, (Kind.A1, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_B {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.B, i) v = some w) :
    ((Kind.B, i), v, w) ∈ edgeList n ∨ (v, (Kind.B, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_B2 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.B2, i) v = some w) :
    ((Kind.B2, i), v, w) ∈ edgeList n ∨ (v, (Kind.B2, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_B1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.B1, i) v = some w) :
    ((Kind.B1, i), v, w) ∈ edgeList n ∨ (v, (Kind.B1, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_C {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.C, i) v = some w) :
    ((Kind.C, i), v, w) ∈ edgeList n ∨ (v, (Kind.C, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_C2 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.C2, i) v = some w) :
    ((Kind.C2, i), v, w) ∈ edgeList n ∨ (v, (Kind.C2, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_C1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.C1, i) v = some w) :
    ((Kind.C1, i), v, w) ∈ edgeList n ∨ (v, (Kind.C1, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_D {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.D, i) v = some w) :
    ((Kind.D, i), v, w) ∈ edgeList n ∨ (v, (Kind.D, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_D2 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.D2, i) v = some w) :
    ((Kind.D2, i), v, w) ∈ edgeList n ∨ (v, (Kind.D2, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_D1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.D1, i) v = some w) :
    ((Kind.D1, i), v, w) ∈ edgeList n ∨ (v, (Kind.D1, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO_E {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {v : Pt} {w : ℕ} (h : wtO n (Kind.E, i) v = some w) :
    ((Kind.E, i), v, w) ∈ edgeList n ∨ (v, (Kind.E, i), w) ∈ edgeList n := by
  obtain ⟨k2, j⟩ := v
  simp only [bas_mem_edgeList']
  cases k2 <;> simp only [wtO] at h <;> (try split_ifs at h) <;> simp at h <;> subst h <;>
    (try casesm* _ ∧ _) <;> (try subst_vars) <;>
    simp [interfaceEdges, pathTwo, edgesF0, edgesInterior, edgesUpper, edgesLower, edgesFn, bW, cW,
      and_or_left, exists_or] <;> omega
theorem bas_mem_of_wtO {n : ℕ} (hn : 1 ≤ n) {u v : Pt} {w : ℕ} (h : wtO n u v = some w) :
    (u, v, w) ∈ edgeList n ∨ (v, u, w) ∈ edgeList n := by
  obtain ⟨k1, i⟩ := u
  cases k1
  · exact bas_mem_of_wtO_A hn h
  · exact bas_mem_of_wtO_A2 hn h
  · exact bas_mem_of_wtO_A1 hn h
  · exact bas_mem_of_wtO_B hn h
  · exact bas_mem_of_wtO_B2 hn h
  · exact bas_mem_of_wtO_B1 hn h
  · exact bas_mem_of_wtO_C hn h
  · exact bas_mem_of_wtO_C2 hn h
  · exact bas_mem_of_wtO_C1 hn h
  · exact bas_mem_of_wtO_D hn h
  · exact bas_mem_of_wtO_D2 hn h
  · exact bas_mem_of_wtO_D1 hn h
  · exact bas_mem_of_wtO_E hn h
theorem bas_wtO_self (n : ℕ) (x : Pt) : wtO n x x = none := by
  obtain ⟨k, i⟩ := x
  cases k <;> simp only [wtO] <;> (try split_ifs) <;> simp_all <;> omega
theorem bas_wtP_self (n : ℕ) (x : Pt) : wtP n x x = none := by
  simp [wtP, bas_wtO_self]
theorem bas_exists_mem_of_wtP {n : ℕ} (hn : 1 ≤ n) {u v : Pt} {w : ℕ} (h : wtP n u v = some w) :
    ∃ t ∈ edgeList n, s(t.1, t.2.1) = s(u, v) ∧ t.2.2 = w := by
  have h' : wtO n u v = some w ∨ wtO n v u = some w := by
    unfold wtP at h
    cases h1 : wtO n u v with
    | none => rw [h1] at h; simp at h; exact Or.inr h
    | some a => rw [h1] at h; simp at h; subst h; exact Or.inl rfl
  rcases h' with h' | h'
  · rcases bas_mem_of_wtO hn h' with hm | hm
    · exact ⟨_, hm, rfl, rfl⟩
    · exact ⟨_, hm, Sym2.eq_swap, rfl⟩
  · rcases bas_mem_of_wtO hn h' with hm | hm
    · exact ⟨_, hm, Sym2.eq_swap, rfl⟩
    · exact ⟨_, hm, rfl, rfl⟩
theorem edgeWeight?_eq (n : ℕ) (hn : 1 ≤ n) (u v : Pt) : edgeWeight? n s(u, v) = wtP n u v := by
  unfold edgeWeight?
  cases hf : (edgeList n).find? (fun t => decide (s(t.1, t.2.1) = s(u, v))) with
  | none =>
    simp only [Option.map_none]
    rw [List.find?_eq_none] at hf
    cases hw : wtP n u v with
    | none => rfl
    | some w =>
      obtain ⟨t, ht, he, -⟩ := bas_exists_mem_of_wtP hn hw
      exact absurd (by simpa using he) (hf t ht)
  | some t =>
    simp only [Option.map_some]
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hw := bas_wtP_of_mem hn hm
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hw]
    · rw [wtP_comm, ← h1, ← h2, hw]
theorem G_adj_iff (n : ℕ) (hn : 1 ≤ n) (u v : Vtx n) : (G n).Adj u v ↔ (wtP n u.1 v.1).isSome := by
  rw [G, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_setOf_eq, Sym2.map_mk, edgeWeight?_eq n hn]
  constructor
  · exact fun h => h.1
  · intro h; refine ⟨h, ?_⟩
    rintro rfl; rw [bas_wtP_self] at h; simp at h
theorem weight_mk (n : ℕ) (hn : 1 ≤ n) (u v : Vtx n) :
    weight n s(u, v) = (wtP n u.1 v.1).getD (2 * maxWeight n + 1) := by
  simp only [weight, Sym2.map_mk, edgeWeight?_eq n hn]
theorem bas_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem wtP_le_maxWeight {n : ℕ} (hn : 1 ≤ n) {u v : Pt} {w : ℕ} (h : wtP n u v = some w) :
    w ≤ maxWeight n := by
  obtain ⟨t, ht, -, rfl⟩ := bas_exists_mem_of_wtP hn h
  exact bas_le_foldr_max _ _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
theorem bas_map_val_inj (n : ℕ) : Function.Injective (Sym2.map (Subtype.val : Vtx n → Pt)) :=
  Sym2.map.injective Subtype.val_injective
theorem raw_injective (n : ℕ) : Function.Injective (raw (n := n)) := by
  intro H K h
  exact Finset.image_injective (bas_map_val_inj n) h
theorem card_raw {n : ℕ} (H : Finset (Sym2 (Vtx n))) : (raw H).card = H.card :=
  Finset.card_image_of_injective _ (bas_map_val_inj n)
theorem mem_raw_mk {n : ℕ} {H : Finset (Sym2 (Vtx n))} (u v : Vtx n) :
    s(u.1, v.1) ∈ raw H ↔ s(u, v) ∈ H := by
  rw [raw, ← Sym2.map_mk]
  exact (bas_map_val_inj n).mem_finset_image
theorem raw_lift (n : ℕ) (S : Finset (Sym2 Pt)) (hS : ∀ e ∈ S, ∀ p ∈ e, p ∈ vertices n) :
    raw (lift n S) = S := by
  ext e
  simp only [raw, lift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact hf
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∈ vertices n := hS _ he a (Sym2.mem_mk_left a b)
      have hb : b ∈ vertices n := hS _ he b (Sym2.mem_mk_right a b)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa using he, by simp⟩
theorem bas_good_mk {n : ℕ} {a b : Pt} : (∀ p ∈ s(a, b), p ∈ vertices n) ↔
    (IsVertex n a = true ∧ IsVertex n b = true) := by
  simp [mem_vertices_iff]
theorem stateEdges_mem_vertices (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) :
    ∀ e ∈ stateEdges n s, ∀ p ∈ e, p ∈ vertices n := by
  intro e he
  simp only [stateEdges, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at he
  have hX : ∀ i, 1 ≤ i → i ≤ n → IsVertex n (endX s i) = true ∧ IsVertex n (endY s i) = true := by
    intro i h1 h2
    simp only [endX, endY]; split_ifs <;> simp [IsVertex] <;> omega
  have hA : ∀ i, i < n → IsVertex n (endA s i) = true ∧ IsVertex n (endB s i) = true := by
    intro i h1
    simp only [endA, endB]; split_ifs <;> simp [IsVertex] <;> omega
  rcases he with ((h | h) | h) | h | h
  · simp only [fixedEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range',
      List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with ⟨i, hi, h⟩ | ⟨i, ⟨j, hj, rfl⟩, h⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [bas_good_mk] <;> simp [IsVertex] <;> omega
    · rcases h with rfl | rfl <;> rw [bas_good_mk] <;> simp [IsVertex] <;> omega
  · simp only [pairsF0] at h
    obtain ⟨hA1, hB1⟩ := hA 0 hn
    split_ifs at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at h <;>
      rcases h with rfl | rfl <;> rw [bas_good_mk] <;>
      (constructor <;> first | assumption | (simp [IsVertex]; try omega))
  · simp only [List.mem_flatMap, List.mem_range', List.mem_append] at h
    obtain ⟨i, ⟨j, hj, rfl⟩, h⟩ := h
    simp only [one_mul] at h
    obtain ⟨hX1, hY1⟩ := hX (1 + j) (by omega) (by omega)
    obtain ⟨hA1, hB1⟩ := hA (1 + j) (by omega)
    rcases h with h | h
    · simp only [pairsUpper] at h
      split at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at h <;>
        rcases h with rfl | rfl <;> rw [bas_good_mk] <;>
        (constructor <;> first | assumption | (simp [IsVertex]; try omega))
    · simp only [pairsLower] at h
      split at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at h <;>
        rcases h with rfl | rfl | rfl <;> rw [bas_good_mk] <;>
        (constructor <;> first | assumption | (simp [IsVertex]; try omega))
  · subst h; rw [bas_good_mk]; exact ⟨by simp [IsVertex], (hX n hn le_rfl).1⟩
  · subst h; rw [bas_good_mk]; exact ⟨by simp [IsVertex], (hX n hn le_rfl).2⟩
theorem raw_tourOf (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) : raw (tourOf n s) = stateEdges n s :=
  raw_lift n _ (stateEdges_mem_vertices n hn s)
section General
variable {V : Type} [Fintype V] [DecidableEq V]
theorem bas_deg_ncard (H : Finset (Sym2 V)) (hH : ∀ e ∈ H, ¬ e.IsDiag) (v : V) :
    (H.filter (fun e => v ∈ e)).card = {u | s(v, u) ∈ H}.ncard := by
  have h1 : {u | s(v, u) ∈ H} = ↑(Finset.univ.filter (fun u => s(v, u) ∈ H)) := by
    ext u; simp
  rw [h1, Set.ncard_coe_finset]
  have h2 : H.filter (fun e => v ∈ e) =
      (Finset.univ.filter (fun u => s(v, u) ∈ H)).image (fun u => s(v, u)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hv⟩
      refine ⟨Sym2.Mem.other hv, ?_, ?_⟩
      · rw [Sym2.other_spec hv]; exact he
      · exact Sym2.other_spec hv
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left v u⟩
  rw [h2, Finset.card_image_of_injective]
  intro a b hab
  exact (Sym2.congr_right.mp hab)
theorem bas_walk_deg {G : SimpleGraph V} {v : V} (w : G.Walk v v) (hw : w.IsCycle) (x : V)
    (hx : x ∈ w.support) : (w.edges.toFinset.filter (fun e => x ∈ e)).card = 2 := by
  rw [bas_deg_ncard]
  · rw [← hw.ncard_neighborSet_toSubgraph_eq_two hx]
    congr 1
    ext u
    simp [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
theorem IsTourOf.subset {G : SimpleGraph V} {H : Finset (Sym2 V)} (h : IsTourOf G H) :
    ∀ e ∈ H, e ∈ G.edgeSet := by
  obtain ⟨v, w, hw, rfl⟩ := h
  intro e he
  exact w.edges_subset_edgeSet (List.mem_toFinset.mp he)
theorem IsTourOf.deg {G : SimpleGraph V} {H : Finset (Sym2 V)} (h : IsTourOf G H) (v : V) :
    (H.filter (fun e => v ∈ e)).card = 2 := by
  obtain ⟨u, w, hw, rfl⟩ := h
  exact bas_walk_deg w hw.isCycle v (hw.mem_support v)
theorem IsTourOf.card_eq {G : SimpleGraph V} {H : Finset (Sym2 V)} (h : IsTourOf G H) :
    H.card = Fintype.card V := by
  obtain ⟨u, w, hw, rfl⟩ := h
  rw [List.toFinset_card_of_nodup hw.isCycle.edges_nodup, SimpleGraph.Walk.length_edges,
    hw.length_eq]
theorem IsTourOf.cut {G : SimpleGraph V} {H : Finset (Sym2 V)} (h : IsTourOf G H)
    (S : Finset V) (hne : S.Nonempty) (hne' : S ≠ Finset.univ) :
    ∃ x ∈ S, ∃ y, y ∉ S ∧ s(x, y) ∈ H := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra hc; push Not at hc
    exact hne' (Finset.eq_univ_iff_forall.mpr hc)
  obtain ⟨v, w, hw, rfl⟩ := h
  let K := SimpleGraph.fromEdgeSet (w.edges.toFinset : Set (Sym2 V))
  have hsub : ∀ e, e ∈ w.edges → e ∈ K.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨by simpa using he, G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he)⟩
  let w' := w.transfer K hsub
  have hreach : ∀ z, K.Reachable v z := by
    intro z
    have hz : z ∈ w'.support := by
      rw [SimpleGraph.Walk.support_transfer]; exact hw.mem_support z
    exact ⟨w'.takeUntil z hz⟩
  obtain ⟨p⟩ := ((hreach x).symm.trans (hreach y))
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) hx hy
  have hadj := d.adj
  rw [SimpleGraph.fromEdgeSet_adj] at hadj
  exact ⟨d.fst, hd1, d.snd, hd2, by simpa using hadj.1⟩
theorem isTourOf_of [Nonempty V] {G : SimpleGraph V} {H : Finset (Sym2 V)}
    (hsub : ∀ e ∈ H, e ∈ G.edgeSet) (hdeg : ∀ v, (H.filter (fun e => v ∈ e)).card = 2)
    (hconn : ∀ v w : V, (SimpleGraph.fromEdgeSet (H : Set (Sym2 V))).Reachable v w) :
    IsTourOf G H := by
  classical
  let K := SimpleGraph.fromEdgeSet (H : Set (Sym2 V))
  have hnd : ∀ e ∈ H, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (hsub e he)
  have hnb : ∀ v, K.neighborSet v = {u | s(v, u) ∈ H} := by
    intro v; ext u
    simp only [SimpleGraph.mem_neighborSet, K, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq,
      Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, ?_⟩
      intro hvu; subst hvu; exact hnd _ h (Sym2.mk_isDiag_iff.mpr rfl)
  have hcyc : K.IsCycles := by
    intro v _
    rw [hnb, ← bas_deg_ncard H hnd, hdeg]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : (K.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hnb, ← bas_deg_ncard H hnd, hdeg]; norm_num
  have hsupp : (K.connectedComponentMk v).supp = Set.univ := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x v)
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K.connectedComponentMk v) (SimpleGraph.ConnectedComponent.connectedComponentMk_mem) hne
  rw [hsupp] at hverts
  have hall : ∀ x, x ∈ p.support.tail := by
    intro x
    have hx : x ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts]; trivial
    by_cases hxv : x = v
    · subst hxv; exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
    · rw [← SimpleGraph.Walk.cons_tail_support] at hx
      exact (List.mem_cons.mp hx).resolve_left hxv
  have hlen : p.length = Fintype.card V := by
    have h1 : p.support.tail.toFinset = Finset.univ := by
      ext x; simp [hall x]
    have h2 := List.toFinset_card_of_nodup hp.support_nodup
    rw [h1, Finset.card_univ] at h2
    rw [h2, List.length_tail, SimpleGraph.Walk.length_support]; simp
  have hle : K ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    exact hsub _ hab.1
  let q := p.mapLe hle
  have hq : q.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨hp.mapLe hle, by rw [SimpleGraph.Walk.length_mapLe, hlen]⟩
  have hT : IsTourOf G q.edges.toFinset := ⟨v, q, hq, rfl⟩
  have hTH : q.edges.toFinset ⊆ H := by
    intro e he
    rw [List.mem_toFinset, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  refine ⟨v, q, hq, ?_⟩
  apply Finset.Subset.antisymm hTH
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hsub2 : q.edges.toFinset.filter (fun e => a ∈ e) ⊆ H.filter (fun e => a ∈ e) :=
      Finset.filter_subset_filter _ hTH
    have heq := Finset.eq_of_subset_of_card_le hsub2 (by rw [hdeg a, hT.deg a])
    have : s(a, b) ∈ H.filter (fun e => a ∈ e) := Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left a b⟩
    rw [← heq] at this
    exact (Finset.mem_filter.mp this).1
theorem isKSwap_two_iff {τ σ : Finset (Sym2 V)} (h : τ.card = σ.card) :
    IsKSwap 2 τ σ ↔ (τ \ σ).card ≤ 2 := by
  constructor
  · rintro ⟨E₁, E₂, hc, hk, hsub, rfl⟩
    refine le_trans (Finset.card_le_card ?_) hk
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he
    by_contra hn; exact he.2.1 ⟨he.1, hn⟩
  · intro hle
    refine ⟨τ \ σ, σ \ τ, ?_, hle, Finset.sdiff_subset, ?_⟩
    · have h1 := Finset.card_sdiff_add_card_inter τ σ
      have h2 := Finset.card_sdiff_add_card_inter σ τ
      rw [Finset.inter_comm] at h2
      omega
    · ext e; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
end General
end TwoOptAllExp.TSP


