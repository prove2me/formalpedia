-- Prove2me | solution 1 for CombOpt.ShortestPath.theorem_2_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:20:10.542135+00:00
-- url     : https://prove2.me/submissions/de0f2437-d4e6-4dab-b787-50c631bffd1d

import Mathlib
import Definitions.hex_dd.hex_ea.Def_CombOpt_ShortestPath_Digraph_SatisfiesPotentialIneq
import Definitions.hex_5f.hex_14.Def_CombOpt_ShortestPath_Digraph_HasNegativeDicircuit

/-!
Informal proof.
(⇒) For a feasible potential `y` and a dipath `P` from `u` to `v`, telescoping gives
`y v ≤ y u + c(P)`. A dicircuit has `u = v`, so its cost is `≥ 0`.
(⇐) Call a dipath from `u` to `v` simple when its nodes `tails ++ [v]` are distinct. With no
negative dicircuit, every dipath `u → v` can be replaced by a simple one of no larger cost
(induction on the dipath: for `e :: P`, simplify `P` to `Q'`; if `u` is a node of `Q'`, split
`Q' = A ++ B` at `u`; then `e :: A` is a dicircuit, so dropping it does not raise the cost).
Simple dipaths have at most `|V|` arcs, so for each `v` the simple dipaths ending at `v` form a
finite nonempty set (the empty dipath at `v`); let `y v` be the least cost in it. For an arc `e`,
the optimal dipath to `tail e` followed by `e` is a dipath to `head e` of cost `y (tail e) + c e`;
simplify it to get `y (head e) ≤ y (tail e) + c e`.
-/

namespace SP212

open CombOpt.ShortestPath

variable {V E : Type*} (G : Digraph V E)

lemma cost_cons (c : E → ℝ) (e : E) (P : List E) : pathCost c (e :: P) = c e + pathCost c P := by
  simp [pathCost]

lemma cost_append (c : E → ℝ) (A B : List E) :
    pathCost c (A ++ B) = pathCost c A + pathCost c B := by
  simp [pathCost]

lemma dipath_append {u w v : V} {A B : List E} (hA : G.IsDipath u A w) (hB : G.IsDipath w B v) :
    G.IsDipath u (A ++ B) v := by
  induction hA with
  | nil _ => simpa using hB
  | cons e P h _ ih => exact Digraph.IsDipath.cons e _ h (ih hB)

lemma mem_nodes {u v : V} {B : List E} (hB : G.IsDipath u B v) : u ∈ B.map G.tail ++ [v] := by
  cases hB with
  | nil _ => simp
  | cons e P h _ => simp [h]

lemma split {w v x : V} {Q : List E} (hQ : G.IsDipath w Q v) (hx : x ∈ Q.map G.tail ++ [v]) :
    ∃ A B, Q = A ++ B ∧ G.IsDipath w A x ∧ G.IsDipath x B v := by
  induction hQ with
  | nil v =>
    simp at hx
    subst hx
    exact ⟨[], [], rfl, .nil _, .nil _⟩
  | @cons w v e P h hP ih =>
    by_cases hxe : x = G.tail e
    · subst hxe; subst h
      exact ⟨[], e :: P, rfl, .nil _, .cons e P rfl hP⟩
    · have hx' : x ∈ P.map G.tail ++ [v] := by
        simp only [List.map_cons, List.cons_append, List.mem_cons] at hx
        rcases hx with hx | hx
        · exact absurd hx hxe
        · exact hx
      obtain ⟨A, B, rfl, hA, hB⟩ := ih hx'
      exact ⟨e :: A, B, rfl, .cons e A h hA, hB⟩

lemma potential_le {c : E → ℝ} {y : V → ℝ} (hy : G.SatisfiesPotentialIneq c y) {u v : V}
    {P : List E} (hP : G.IsDipath u P v) : y v ≤ y u + pathCost c P := by
  induction hP with
  | nil _ => simp [pathCost]
  | cons e P h _ ih =>
    rw [cost_cons]
    have := hy e
    rw [h] at this
    linarith

lemma simplify {c : E → ℝ} (hneg : ¬ G.HasNegativeDicircuit c) {u v : V} {P : List E}
    (hP : G.IsDipath u P v) :
    ∃ Q, G.IsDipath u Q v ∧ (Q.map G.tail ++ [v]).Nodup ∧ pathCost c Q ≤ pathCost c P := by
  induction hP with
  | nil v => exact ⟨[], .nil v, by simp, le_rfl⟩
  | @cons u v e P h hP ih =>
    obtain ⟨Q', hQ', hnd, hcost⟩ := ih
    by_cases hu : u ∈ Q'.map G.tail ++ [v]
    · obtain ⟨A, B, rfl, hA, hB⟩ := split G hQ' hu
      rw [List.map_append, List.append_assoc, List.nodup_append] at hnd
      obtain ⟨hndA, hndB, hdisj⟩ := hnd
      have huA : u ∉ A.map G.tail := fun hm => hdisj u hm u (mem_nodes G hB) rfl
      have hcirc : G.IsDicircuit u (e :: A) := by
        refine ⟨.cons e A h hA, List.cons_ne_nil _ _, ?_, ?_⟩
        · apply List.Nodup.of_map G.tail
          simpa [h] using And.intro huA hndA
        · simpa [h] using And.intro huA hndA
      have hc : 0 ≤ pathCost c (e :: A) := by
        by_contra hlt
        exact hneg ⟨u, e :: A, hcirc, lt_of_not_ge hlt⟩
      refine ⟨B, hB, hndB, ?_⟩
      rw [cost_append] at hcost
      rw [cost_cons] at hc ⊢
      linarith
    · refine ⟨e :: Q', .cons e Q' h hQ', ?_, ?_⟩
      · simpa [h] using And.intro hu hnd
      · rw [cost_cons, cost_cons]; linarith

end SP212

open CombOpt.ShortestPath in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : Digraph V E) (c : E → ℝ) :
    (∃ y : V → ℝ, G.SatisfiesPotentialIneq c y) ↔ ¬ G.HasNegativeDicircuit c := by
  constructor
  · rintro ⟨y, hy⟩ ⟨u, P, ⟨hP, -, -, -⟩, hlt⟩
    have := SP212.potential_le G hy hP
    linarith
  · intro hneg
    let S : V → Set (List E) := fun v =>
      {P | ∃ u, G.IsDipath u P v ∧ (P.map G.tail ++ [v]).Nodup}
    have hfin : ∀ v, (S v).Finite := fun v =>
      (List.finite_length_le E (Fintype.card V)).subset fun P ⟨_, _, hnd⟩ => by
        have := hnd.length_le_card
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        show P.length ≤ Fintype.card V
        omega
    have hmin : ∀ v, ∃ P ∈ S v, ∀ Q ∈ S v, pathCost c P ≤ pathCost c Q := fun v =>
      Set.exists_min_image (S v) (pathCost c) (hfin v) ⟨[], v, .nil v, by simp⟩
    choose P hP hPmin using hmin
    refine ⟨fun v => pathCost c (P v), fun e => ?_⟩
    obtain ⟨u, hu, -⟩ := hP (G.tail e)
    have hext : G.IsDipath u (P (G.tail e) ++ [e]) (G.head e) :=
      SP212.dipath_append G hu (.cons e [] rfl (.nil _))
    obtain ⟨Q, hQ, hnd, hcost⟩ := SP212.simplify G hneg hext
    have := hPmin (G.head e) Q ⟨u, hQ, hnd⟩
    rw [SP212.cost_append] at hcost
    simp only [pathCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcost ⊢
    unfold pathCost at this
    linarith
