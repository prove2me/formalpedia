-- Prove2me | solution 1 for CombOpt.SpanningTree.connected_iff_no_empty_cut
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:29:32.218531+00:00
-- url     : https://prove2.me/submissions/08b97fe5-a7ef-404e-a39c-42e664bde897

import Mathlib
import Definitions.hex_fa.hex_6c.Def_CombOpt_SpanningTree_Graph_SpanConnected
import Definitions.hex_28.hex_d5.Def_CombOpt_SpanningTree_Graph_cut

/-!
Informal proof. (→) Let `a ∈ A`, `b ∉ A` and take a walk from `a` to `b`. Along the walk there is
a first step from a node in `A` to a node outside `A`; its edge has one end in `A` and one outside,
so it lies in `δ(A)`, which is therefore nonempty.
(←) Fix a node `v` and let `A` be the set of nodes `w` with a walk from `w` to `v`. Then `v ∈ A`.
If an edge has ends `a ∈ A` and `b ∉ A`, then `a ≠ b` and prepending the edge to a walk from `a`
gives a walk from `b` to `v`, so `b ∈ A`, a contradiction. Hence `δ(A) = ∅`, so `A = V`: every node
has a walk to `v`. Every walk uses only edges of `E`, so `G` is connected.
-/

open CombOpt.SpanningTree

theorem spanTree_walk_cross {V E : Type*} [Fintype E] (G : CombOpt.SpanningTree.Graph V E) (A : Finset V) :
    ∀ {u w : V} (p : G.Walk u w), u ∈ A → w ∉ A → ∃ e ∈ p.edges, e ∈ G.cut A := by
  intro u w p
  induction p with
  | nil v => intro h1 h2; exact absurd h1 h2
  | @cons x y z e h p ih =>
    intro hx hz
    by_cases hy : y ∈ A
    · obtain ⟨f, hf, hfc⟩ := ih hy hz
      exact ⟨f, by simp [Graph.Walk.edges, hf], hfc⟩
    · refine ⟨e, by simp [Graph.Walk.edges], ?_⟩
      classical
      simp only [Graph.cut, Finset.mem_filter, Finset.mem_univ, true_and, h]
      exact ⟨⟨x, Sym2.mem_mk_left x y, hx⟩, ⟨y, Sym2.mem_mk_right x y, hy⟩⟩

theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.SpanningTree.Graph V E) :
    G.SpanConnected Finset.univ ↔
      ¬ ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ G.cut A = ∅ := by
  classical
  constructor
  · rintro hc ⟨A, ⟨a, ha⟩, hA, hcut⟩
    obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
      by_contra h
      exact hA (Finset.eq_univ_iff_forall.mpr fun b => by_contra fun hb => h ⟨b, hb⟩)
    obtain ⟨p, -⟩ := hc a b
    obtain ⟨e, -, he⟩ := spanTree_walk_cross G A p ha hb
    simp [hcut] at he
  · intro hno u v
    let A : Finset V := Finset.univ.filter (fun w => Nonempty (G.Walk w v))
    have hvA : v ∈ A := by simp [A]; exact ⟨CombOpt.SpanningTree.Graph.Walk.nil v⟩
    have hcut : G.cut A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Graph.cut, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩ := he
      have hab : b ≠ a := fun h => hbA (h ▸ haA)
      have hends : G.ends e = s(b, a) := (Sym2.mem_and_mem_iff hab).mp ⟨hb, ha⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at haA hbA
      obtain ⟨p⟩ := haA
      exact hbA ⟨CombOpt.SpanningTree.Graph.Walk.cons e hends p⟩
    have hAu : A = Finset.univ := by
      by_contra h
      exact hno ⟨A, ⟨v, hvA⟩, h, hcut⟩
    have hu : u ∈ A := hAu ▸ Finset.mem_univ u
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨p⟩ := hu
    exact ⟨p, fun e _ => Finset.mem_univ e⟩
