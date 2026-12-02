-- Prove2me | solution 1 for NashWilliams61.TreePacking.theorem_1_necessity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:36:31.502156+00:00
-- url     : https://prove2.me/submissions/b59f7e86-4d1e-46aa-b3e8-acd5c3f0ba82

import Mathlib
import Definitions.hex_b6.hex_db.Def_NagamochiIbaraki_EdgeConn_Multigraph
import Definitions.hex_b8.hex_fb.Def_NashWilliams61_TreePacking_Graphs
open NagamochiIbaraki.EdgeConn

set_option autoImplicit false
open scoped BigOperators
open NashWilliams61.TreePacking NagamochiIbaraki.EdgeConn

private theorem a179_combin_reachable_map {V W : Type*} {G : SimpleGraph V}
    (f : V → W) {u v : V} (h : G.Reachable u v) :
    (G.map f).Reachable (f u) (f v) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v w huv p ih =>
    by_cases h : f u = f v
    · simpa only [h] using ih
    · exact (SimpleGraph.map_adj_apply' huv h).reachable.trans ih

private theorem a179_combin_tree_partition_lower
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (T : Finset E) (hT : (edgeGraph ends T).Connected)
    (P : Finpartition (Finset.univ : Finset V)) :
    (P.parts.card : ℤ) - 1 ≤ ((T ∩ crossing ends P).card : ℤ) := by
  classical
  let f : V → P.parts := fun v => ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
  have hf : Function.Surjective f := by
    intro X
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts X.property
    exact ⟨v, Subtype.ext (P.part_eq_of_mem X.property hv)⟩
  let G := (edgeGraph ends T).map f
  haveI : Nonempty P.parts := hT.nonempty.map f
  have hG : G.Connected := by
    constructor
    intro X Y
    obtain ⟨u, rfl⟩ := hf X
    obtain ⟨v, rfl⟩ := hf Y
    exact a179_combin_reachable_map f (hT u v)
  have he : G.edgeFinset ⊆ (T ∩ crossing ends P).image (fun e => Sym2.map f (ends e)) := by
    intro b hb
    obtain ⟨⟨X, Y⟩, rfl⟩ := Sym2.mk_surjective b
    change s(X, Y) ∈ G.edgeFinset at hb
    have hXY : G.Adj X Y := by
      simpa only [SimpleGraph.mem_edgeSet] using (G.mem_edgeFinset.mp hb)
    obtain ⟨hne, u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj' f (edgeGraph ends T) X Y).mp hXY
    have hedge : s(u, v) ∈ ends '' (T : Set E) :=
      huv.1
    obtain ⟨e, heT, heuv⟩ := hedge
    refine Finset.mem_image.mpr ⟨e, Finset.mem_inter.mpr ⟨heT, ?_⟩, ?_⟩
    · simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨u, v, heuv, ?_⟩
      intro hp
      apply hne
      calc
        X = f u := hu.symm
        _ = f v := Subtype.ext hp
        _ = Y := hv
    · rw [heuv, Sym2.map_mk, hu, hv]
      rfl
  have hc : G.edgeFinset.card ≤ (T ∩ crossing ends P).card :=
    (Finset.card_le_card he).trans (Finset.card_image_le)
  have hv : P.parts.card ≤ G.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, SimpleGraph.edgeFinset_card]
      using hG.card_vert_le_card_edgeSet_add_one
  have hh : P.parts.card ≤ (T ∩ crossing ends P).card + 1 := by omega
  have hhZ : (P.parts.card : ℤ) ≤ ((T ∩ crossing ends P).card : ℤ) + 1 := by
    exact_mod_cast hh
  omega

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (k : ℕ)
    (hk : 0 < k) (hT : HasKTrees k ends) : IsAdmissible k ends := by
  classical
  obtain ⟨T, hdisj, htree⟩ := hT
  intro P
  have hc (i : Fin k) : (edgeGraph ends (T i)).Connected := by
    haveI : Nonempty V := by
      obtain ⟨v, hv⟩ := (htree i).2.1
      exact ⟨v⟩
    exact ⟨fun u v => (htree i).2.2.2.2 u (Finset.mem_univ u) v (Finset.mem_univ v)⟩
  have hs : (k : ℤ) * ((P.parts.card : ℤ) - 1) ≤
      ∑ i : Fin k, ((T i ∩ crossing ends P).card : ℤ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i hi =>
      a179_combin_tree_partition_lower ends (T i) (hc i) P)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => T i ∩ crossing ends P) := by
    intro i hi j hj hij
    exact (hdisj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : (∑ i : Fin k, (T i ∩ crossing ends P).card) ≤ (crossing ends P).card := by
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp he).2
  have heZ : (∑ i : Fin k, ((T i ∩ crossing ends P).card : ℤ)) ≤
      ((crossing ends P).card : ℤ) := by exact_mod_cast he
  exact hs.trans heZ
