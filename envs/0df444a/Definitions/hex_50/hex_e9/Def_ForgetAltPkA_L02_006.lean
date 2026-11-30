-- Prove2me | Definitions.hex_50.hex_e9.Def_ForgetAltPkA_L02_006
-- name    : ForgetAltPkA_L02_006
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:36.939229+00:00
-- url     : https://prove2.me/theorems/50e96f8e-ebe1-5ba7-aaaf-1468e5e8a754
-- title:
--   Forgetting Alternation packaged proof, part 02_006
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L02_006` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG2
open ForgetAlt BergeMatching.Core SimpleGraph
section transfer
variable {V' V : Type} {G' : SimpleGraph V'} {G : SimpleGraph V} (M' : G'.Subgraph) (M : G.Subgraph)
  (φ : V' → V) (hinj : Function.Injective φ) (hG : ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b))
  (hMa : ∀ a b, M'.Adj a b ↔ M.Adj (φ a) (φ b)) (hcov : ∀ v w, G.Adj v w → ∃ a, φ a = v)
def homOf : G' →g G := ⟨φ, fun h => (hG _ _).1 h⟩
theorem homOf_apply (a : V') : homOf φ hG a = φ a := rfl
include hMa in
theorem mem_edgeSet_map (e : Sym2 V') : e ∈ M'.edgeSet ↔ e.map φ ∈ M.edgeSet := by
  induction e using Sym2.ind with
  | _ a b => simp only [Sym2.map_mk, Subgraph.mem_edgeSet]; exact hMa a b
include hinj hMa hcov in
theorem neutral_iff (a : V') : IsNeutral M' a ↔ IsNeutral M (φ a) := by
  constructor
  · intro h e he hae
    induction e using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet] at he
      have hxy : G.Adj x y := M.adj_sub he
      obtain ⟨c, rfl⟩ := hcov x y hxy
      obtain ⟨d, rfl⟩ := hcov y _ hxy.symm
      rw [← hMa] at he
      apply h s(c, d) (Subgraph.mem_edgeSet.2 he)
      rcases Sym2.mem_iff.1 hae with h1 | h1
      · rw [hinj h1]; exact Sym2.mem_mk_left _ _
      · rw [hinj h1]; exact Sym2.mem_mk_right _ _
  · intro h e he hae
    apply h (e.map φ) ((mem_edgeSet_map M' M φ hMa e).1 he)
    exact Sym2.mem_map.2 ⟨a, hae, rfl⟩
include hinj hMa hG hcov in
theorem augPath_map_iff {a b : V'} (q : G'.Walk a b) :
    IsAugPath M (q.map (homOf φ hG)) ↔ IsAugPath M' q := by
  unfold IsAugPath IsAltPath IsAlternatingWrt
  have hf : Function.Injective (homOf φ hG) := hinj
  rw [Walk.isPath_map_iff_of_injective hf, Walk.isTrail_map_iff_of_injective hf, Walk.edges_map,
    List.isChain_map]
  simp only [homOf_apply]
  rw [neutral_iff M' M φ hinj hMa hcov a, neutral_iff M' M φ hinj hMa hcov b,
    hinj.ne_iff]
  have : ∀ e : Sym2 V', (Sym2.map (homOf φ hG) e ∈ M.edgeSet) ↔ e ∈ M'.edgeSet :=
    fun e => (mem_edgeSet_map M' M φ hMa e).symm
  simp only [this]
include hcov hG in
theorem pullback_aux {u v : V} (p : G.Walk u v) :
    ∀ a, φ a = u → ∃ b, φ b = v ∧ ∃ q : G'.Walk a b, q.support.map φ = p.support := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, Walk.nil, by simp [ha]⟩
  | @cons u w v h p ih =>
    intro a ha
    obtain ⟨c, hc⟩ := hcov w u h.symm
    obtain ⟨b, hb, q, hq⟩ := ih c hc
    subst ha hc
    exact ⟨b, hb, Walk.cons ((hG _ _).2 h) q, by simp [hq]⟩
include hcov hG in
theorem pullback {u v : V} (p : G.Walk u v) (huv : u ≠ v) :
    ∃ (a b : V') (q : G'.Walk a b), φ a = u ∧ φ b = v ∧ p.support = q.support.map φ := by
  have hu : ∃ a, φ a = u := by
    cases p with
    | nil => exact absurd rfl huv
    | cons h _ => exact hcov _ _ h
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb, q, hq⟩ := pullback_aux φ hG hcov p a ha
  exact ⟨a, b, q, ha, hb, hq.symm⟩
include hinj hMa hG hcov in
theorem augLen_eq : augLen M' = augLen M := by
  apply le_antisymm
  · refine le_iInf fun u => le_iInf fun v => le_iInf fun p => le_iInf fun hp => ?_
    obtain ⟨a, b, q, rfl, rfl, hs⟩ := pullback φ hG hcov p hp.2.1
    have hpq : p = q.map (homOf φ hG) := Walk.ext_support (hs.trans (Walk.support_map (homOf φ hG) q).symm)
    subst hpq
    exact le_of_le_of_eq
      (iInf₂_le_of_le a b (iInf₂_le q ((augPath_map_iff M' M φ hinj hG hMa hcov q).1 hp)))
      (congrArg (fun k : ℕ => (k : ℕ∞)) (Walk.length_map (homOf φ hG) q).symm)
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun q => le_iInf fun hq => ?_
    have := (augPath_map_iff M' M φ hinj hG hMa hcov q).2 hq
    rw [← Walk.length_map (homOf φ hG)]
    exact iInf₂_le_of_le (φ a) (φ b) (iInf₂_le (q.map (homOf φ hG)) this)
include hinj hMa hG hcov in
theorem shortest_map_iff {a b : V'} (q : G'.Walk a b) :
    IsShortestAugPath M (q.map (homOf φ hG)) ↔ IsShortestAugPath M' q := by
  unfold IsShortestAugPath
  rw [augPath_map_iff M' M φ hinj hG hMa hcov, Walk.length_map, augLen_eq M' M φ hinj hG hMa hcov]
include hinj hMa hG hcov in
theorem disjointSAP_map (A : List (List V')) (hA : IsDisjointSAPFamily M' A) :
    IsDisjointSAPFamily M (A.map (List.map φ)) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨u, v, q, hq, rfl⟩ := hA.1 l' hl'
    exact ⟨φ u, φ v, q.map (homOf φ hG), (shortest_map_iff M' M φ hinj hG hMa hcov q).2 hq,
      Walk.support_map _ _⟩
  · rw [List.pairwise_map]
    exact hA.2.imp (fun h => List.disjoint_map hinj h)
include hinj hMa hG hcov in
theorem maximalSAP_map (A : List (List V')) (hA : IsMaximalSAPFamily M' A) :
    IsMaximalSAPFamily M (A.map (List.map φ)) := by
  refine ⟨disjointSAP_map M' M φ hinj hG hMa hcov A hA.1, ?_⟩
  intro u v p hp
  obtain ⟨a, b, q, rfl, rfl, hs⟩ := pullback φ hG hcov p hp.1.2.1
  have hpq : p = q.map (homOf φ hG) := Walk.ext_support (hs.trans (Walk.support_map (homOf φ hG) q).symm)
  subst hpq
  obtain ⟨l, hl, hnd⟩ := hA.2 a b q ((shortest_map_iff M' M φ hinj hG hMa hcov q).1 hp)
  refine ⟨l.map φ, List.mem_map_of_mem hl, fun hd => hnd ?_⟩
  rw [hs] at hd
  intro x hx hx'
  exact hd (List.mem_map_of_mem hx) (List.mem_map_of_mem hx')
end transfer
variable {n : ℕ}
theorem nodup_foldl_addV (l acc : List (Fin n)) (h : acc.Nodup) : (l.foldl addV acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold addV
    split_ifs with ha
    · exact h
    · exact h.append (List.nodup_singleton a) (by simpa using ha)
theorem nodup_vertsOf (x : AugInstance n) : (vertsOf x).Nodup :=
  nodup_foldl_addV _ _ List.nodup_nil
theorem il_injective (x : AugInstance n) : Function.Injective (il x) := by
  intro i j h
  exact Fin.ext ((nodup_vertsOf x).getElem_inj_iff.1 h)
theorem rl_il (x : AugInstance n) (i : Fin (n0 x)) : rl x (il x i) = i.1 :=
  (nodup_vertsOf x).idxOf_getElem i.1 i.2
theorem il_rl (x : AugInstance n) {v : Fin n} (hv : v ∈ vertsOf x) :
    il x ⟨rl x v, rl_lt hv⟩ = v :=
  List.getElem_idxOf _
theorem fin_eq_iff (x : AugInstance n) {v : Fin n} (hv : v ∈ vertsOf x) (i : Fin (n0 x)) :
    (⟨rl x v, rl_lt hv⟩ : Fin (n0 x)) = i ↔ v = il x i := by
  constructor
  · rintro rfl; exact (il_rl x hv).symm
  · rintro rfl; exact Fin.ext (rl_il x i)
theorem x0_edge_iff (x : AugInstance n) (i j : Fin (n0 x)) (P : Bool → Prop) :
    (∃ e ∈ (x0 x).edges, P e.2.2 ∧ e.1 = i ∧ e.2.1 = j) ↔
      (∃ e ∈ x.edges, P e.2.2 ∧ e.1 = il x i ∧ e.2.1 = il x j) := by
  simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hP, h1, h2⟩
    exact ⟨e, he, hP, (fin_eq_iff x (mem_vertsOf_of_edge he).1 i).1 h1,
      (fin_eq_iff x (mem_vertsOf_of_edge he).2 j).1 h2⟩
  · rintro ⟨e, he, hP, h1, h2⟩
    exact ⟨_, ⟨e, he, rfl⟩, hP, (fin_eq_iff x (mem_vertsOf_of_edge he).1 i).2 h1,
      (fin_eq_iff x (mem_vertsOf_of_edge he).2 j).2 h2⟩
theorem G0_adj (x : AugInstance n) (i j : Fin (n0 x)) :
    (G0 x).Adj i j ↔ x.graph.Adj (il x i) (il x j) := by
  have h := x0_edge_iff x i j (fun _ => True)
  have h' := x0_edge_iff x j i (fun _ => True)
  simp only [true_and] at h h'
  simp only [G0, AugInstance.graph, SimpleGraph.fromRel_adj, h, h', (il_injective x).ne_iff]
theorem M0_adj (x : AugInstance n) (i j : Fin (n0 x)) :
    (M0 x).Adj i j ↔ x.matching.Adj (il x i) (il x j) := by
  have h := x0_edge_iff x i j (fun b => b = true)
  have h' := x0_edge_iff x j i (fun b => b = true)
  simp only [M0, AugInstance.matching, AugInstance.matchGraph, SimpleGraph.fromRel_adj, h, h',
    (il_injective x).ne_iff]
theorem cover (x : AugInstance n) (v w : Fin n) (h : x.graph.Adj v w) : ∃ i, il x i = v := by
  simp only [AugInstance.graph, SimpleGraph.fromRel_adj] at h
  have hv : v ∈ vertsOf x := by
    rcases h.2 with ⟨e, he, h1, -⟩ | ⟨e, he, -, h2⟩
    · rw [← h1]; exact (mem_vertsOf_of_edge he).1
    · rw [← h2]; exact (mem_vertsOf_of_edge he).2
  exact ⟨_, il_rl x hv⟩
theorem relabel : M_relabel := by
  intro n x _ A0
  exact ⟨disjointSAP_map (M0 x) x.matching (il x) (il_injective x) (G0_adj x) (M0_adj x) (cover x) A0,
    maximalSAP_map (M0 x) x.matching (il x) (il_injective x) (G0_adj x) (M0_adj x) (cover x) A0⟩
end ForgetAlt.FA.MG2
end


