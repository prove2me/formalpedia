-- Prove2me | solution 1 for ARTreeCover.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:41:41.227085+00:00
-- url     : https://prove2.me/submissions/5b512eae-9fc1-4bf2-92b3-9fd2545feb33

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_2a.hex_31.Def_ARTreeCover_IsForestCover

open scoped ENNReal
open ARTreeCover

open SimpleGraph

private theorem forest_mono {V : Type} (A B : WForest V) (h : A.graph ≤ B.graph)
    (hw : ∀ e ∈ A.graph.edgeSet, B.w e = A.w e) (u v : V) : B.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h) ?_
  rw [Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => hw e (p.edges_subset_edgeSet he))]

private theorem span_dist {V : Type} (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

private theorem extend_span {V : Type} (G : WGraph V) (A : WForest V)
    (hc : G.graph.Connected) (hs : A.IsSpanning G) :
    ∃ B : WForest V, B.graph.Preconnected ∧ B.IsSpanning G ∧ ∀ u v, B.dist u v ≤ A.dist u v := by
  obtain ⟨T, hAT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hs.1 A.acyclic
  let B : WForest V := ⟨T, ht.isAcyclic, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (edgeSet_mono hTG he))⟩
  exact ⟨B, ht.preconnected, ⟨hTG, fun _ _ => rfl⟩,
    forest_mono A B hAT (fun e he => (hs.2 e he).symm)⟩

private theorem isolate {V : Type} (A : WForest V) (r : V) :
    ∃ B : WForest V, (∀ a b c d, B.graph.Adj a b → B.graph.Adj c d → B.graph.Reachable a c) ∧
      (∀ u v, A.dist u v ≤ B.dist u v) ∧ (∀ v, B.dist r v ≤ A.dist r v) ∧
      (∀ G, A.IsSpanning G → B.IsSpanning G) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun a b => A.graph.Adj a b ∧ A.graph.Reachable r a ∧ A.graph.Reachable r b
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hle : H ≤ A.graph := fun _ _ h => h.1
  let B : WForest V := ⟨H, A.acyclic.anti hle, A.w,
    fun e he => A.w_pos e (edgeSet_mono hle he)⟩
  have keep : ∀ {v : V} (p : A.graph.Walk r v), ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro v p e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      exact ⟨p.edges_subset_edgeSet he,
        (p.takeUntil x (p.fst_mem_support_of_mem_edges he)).reachable,
        (p.takeUntil y (p.snd_mem_support_of_mem_edges he)).reachable⟩
  refine ⟨B, ?_, forest_mono B A hle (fun _ _ => rfl), ?_, ?_⟩
  · intro a b c d ha hc
    obtain ⟨p⟩ := ha.2.1
    obtain ⟨q⟩ := hc.2.1
    exact (p.transfer H (keep p)).reachable.symm.trans (q.transfer H (keep q)).reachable
  · intro v
    refine le_iInf fun p => iInf_le_of_le (p.transfer H (keep p)) ?_
    rw [Walk.edges_transfer]
  · intro G hs
    exact ⟨hle.trans hs.1, fun e he => hs.2 e (edgeSet_mono hle he)⟩

private theorem extend_inf {V : Type} (A : WForest V) :
    ∃ B : WForest V, B.graph.Preconnected ∧ ∀ u v, B.dist u v = A.dist u v := by
  classical
  obtain ⟨T, hAT, _, ht, hr⟩ :=
    (⊤ : SimpleGraph V).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_top A.acyclic
  let B : WForest V := ⟨T, ht, fun e => if e ∈ A.graph.edgeSet then A.w e else ∞,
    by intro e _; split; exact A.w_pos _ ‹_›; exact ENNReal.zero_lt_top⟩
  refine ⟨B, fun u v => show T.Reachable u v by rw [hr]; exact preconnected_top u v, ?_⟩
  intro u v
  refine le_antisymm (forest_mono A B hAT (fun e he => if_pos he) u v) ?_
  refine le_iInf fun p => ?_
  by_cases hp : ∀ e ∈ p.edges, e ∈ A.graph.edgeSet
  · refine iInf_le_of_le (p.transfer A.graph hp) ?_
    rw [Walk.edges_transfer, List.map_congr_left (l := p.edges)
      (f := B.w) (g := A.w) (fun e he => if_pos (hp e he))]
  · push Not at hp
    obtain ⟨e, he, hn⟩ := hp
    exact le_trans (show A.dist u v ≤ B.w e by change _ ≤ if _ then _ else _; rw [if_neg hn]; exact le_top)
      (List.le_sum_of_mem (List.mem_map_of_mem he))

theorem solution {V : Type} [Fintype V] (G : WGraph V) (m : ℕ) (F : Fin m → WForest V)
    (hF : IsForestCover G F) :
    (∃ (m' : ℕ) (T' : Fin m' → WForest V),
      (∀ j a b c d, (T' j).graph.Adj a b → (T' j).graph.Adj c d → (T' j).graph.Reachable a c) ∧
      IsForestCover G T' ∧
      (∀ i u v, ∃ j, (T' j).dist u v ≤ (F i).dist u v) ∧
      ((∀ i, (F i).IsSpanning G) → ∀ j, (T' j).IsSpanning G)) ∧
    ∃ T : Fin m → WForest V,
      (∀ i, (T i).graph.Preconnected) ∧ IsForestCover G T ∧
      (∀ i u v, (T i).dist u v ≤ (F i).dist u v) ∧
      (G.graph.Connected → (∀ i, (F i).IsSpanning G) → ∀ i, (T i).IsSpanning G) := by
  classical
  constructor
  · choose B hconn hup hdown hspan using fun i r => isolate (F i) r
    let e := Fintype.equivFin (Fin m × V)
    refine ⟨_, fun j => B (e.symm j).1 (e.symm j).2, fun _ => hconn _ _,
      fun j u v => (hF _ u v).trans (hup _ _ u v), ?_, fun h _ => hspan _ _ G (h _)⟩
    intro i u v
    exact ⟨e (i,u), by simpa using hdown i u v⟩
  · by_cases h : G.graph.Connected ∧ ∀ i, (F i).IsSpanning G
    · choose B hc hs hd using fun i => extend_span G (F i) h.1 (h.2 i)
      exact ⟨B, hc, fun i => span_dist G _ (hs i), hd, fun _ _ => hs⟩
    · choose B hc hd using fun i => extend_inf (F i)
      exact ⟨B, hc, fun i u v => (hF i u v).trans_eq (hd i u v).symm,
        fun i u v => (hd i u v).le, fun hc hs => (h ⟨hc, hs⟩).elim⟩
