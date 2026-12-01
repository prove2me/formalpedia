-- Prove2me | solution 1 for ForestQuotaEndpoint.forest_quota_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T22:46:10.022794+00:00
-- url     : https://prove2.me/submissions/94916eb8-3446-4627-aa57-c004217da778

import Definitions.hex_f1.hex_af.Def_T69S03ForestQuota
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum

-- ForestBase.lean

-- ForestUpperProof.lean

namespace ForestQuotaEndpoint

open Finset

private noncomputable def componentVertexFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ C.supp

private noncomputable def componentsMet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset G.ConnectedComponent := by
  classical
  exact S.image G.connectedComponentMk

private theorem card_biUnion_le_sum_card {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Finset β) (f : β → Finset α) :
    (A.biUnion f).card ≤ ∑ b ∈ A, (f b).card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert b A hb ih =>
    rw [Finset.sum_insert hb]
    calc
      ((insert b A).biUnion f).card =
          (f b ∪ A.biUnion f).card := by simp [Finset.biUnion_insert]
      _ ≤ (f b).card + (A.biUnion f).card := Finset.card_union_le _ _
      _ ≤ (f b).card + ∑ a ∈ A, (f a).card := Nat.add_le_add_left ih _

/-- A set of k vertices meets at least the quota's minimum number of original
connected components. -/
theorem quota_component_lower_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k c : ℕ)
    (hq : quotaComponentCount G k c)
    (S : Finset V) (hS : S.card = k) :
    c ≤ (componentsMet G S).card := by
  classical
  by_cases hk : k = 0
  · simp [quotaComponentCount, hk] at hq
    subst c
    simp
  · have hq' := hq
    simp [quotaComponentCount, hk] at hq'
    rcases hq' with ⟨hcpos, ⟨A, hAc, hmass⟩, hsmall⟩
    let B : Finset G.ConnectedComponent := componentsMet G S
    have hSsub : S ⊆ B.biUnion (componentVertexFinset G) := by
      intro v hv
      apply Finset.mem_biUnion.mpr
      refine ⟨G.connectedComponentMk v, ?_, ?_⟩
      · change G.connectedComponentMk v ∈ S.image G.connectedComponentMk
        exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      · simp [componentVertexFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
    by_contra hnot
    have hBcard : B.card < c := Nat.lt_of_not_ge hnot
    have hmassB : componentMass G B < k := hsmall B hBcard
    have hcover : (B.biUnion (componentVertexFinset G)).card ≤ componentMass G B := by
      calc
        (B.biUnion (componentVertexFinset G)).card ≤
            ∑ C ∈ B, (componentVertexFinset G C).card :=
          card_biUnion_le_sum_card B (componentVertexFinset G)
        _ = componentMass G B := by
          simp only [componentMass]
          apply Finset.sum_congr rfl
          intro C hC
          rfl
    have : k ≤ componentMass G B := by
      calc
        k = S.card := hS.symm
        _ ≤ (B.biUnion (componentVertexFinset G)).card := Finset.card_le_card hSsub
        _ ≤ componentMass G B := hcover
    omega

private noncomputable def vertexFiberEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    {v : V // G.connectedComponentMk v = C} ≃ C where
  toFun v := ⟨v.val, (SimpleGraph.ConnectedComponent.mem_supp_iff C v.val).mpr v.property⟩
  invFun v := ⟨v.val, (SimpleGraph.ConnectedComponent.mem_supp_iff C v.val).mp v.property⟩
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; rfl

private noncomputable def dartFiberEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    {d : G.Dart // G.connectedComponentMk d.fst = C} ≃ C.toSimpleGraph.Dart where
  toFun d := by
    have hfst := (SimpleGraph.ConnectedComponent.mem_supp_iff C d.val.fst).mpr d.property
    have hsnd := (C.mem_supp_congr_adj d.val.adj).mp hfst
    refine ⟨(⟨d.val.fst, hfst⟩, ⟨d.val.snd, hsnd⟩), ?_⟩
    simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using d.val.adj
  invFun d := by
    refine ⟨⟨(d.fst.val, d.snd.val), ?_⟩,
      (SimpleGraph.ConnectedComponent.mem_supp_iff C d.fst.val).mp d.fst.property⟩
    simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using d.adj
  left_inv d := by
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    rfl
  right_inv d := by
    apply SimpleGraph.Dart.ext
    rfl

/-- In a finite forest, the number of edges plus the number of connected
components is the number of vertices. -/
theorem forest_edge_component_identity
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have hvertices :
      Fintype.card V = ∑ C : G.ConnectedComponent, Fintype.card C := by
    have hfiber (C : G.ConnectedComponent) :
        (Finset.univ.filter fun v : V => G.connectedComponentMk v = C).card =
          Fintype.card C := by
      simpa [Fintype.card_subtype] using
        (Fintype.card_congr (vertexFiberEquiv G C))
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset G.ConnectedComponent))
      (f := G.connectedComponentMk) (by intro v hv; simp)
    simpa [hfiber] using hsum
  have hDartSum :
      Fintype.card G.Dart =
        ∑ C : G.ConnectedComponent, Fintype.card C.toSimpleGraph.Dart := by
    have hfiber (C : G.ConnectedComponent) :
        (Finset.univ.filter fun d : G.Dart =>
          G.connectedComponentMk d.fst = C).card =
          Fintype.card C.toSimpleGraph.Dart := by
      simpa [Fintype.card_subtype] using
        (Fintype.card_congr (dartFiberEquiv G C))
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset G.ConnectedComponent))
      (f := fun d : G.Dart => G.connectedComponentMk d.fst)
      (by intro d hd; simp)
    simpa [hfiber] using hsum
  have hDarts :
      2 * G.edgeFinset.card =
        ∑ C : G.ConnectedComponent, 2 * C.toSimpleGraph.edgeFinset.card := by
    calc
      2 * G.edgeFinset.card = Fintype.card G.Dart :=
        G.dart_card_eq_twice_card_edges.symm
      _ = ∑ C : G.ConnectedComponent, Fintype.card C.toSimpleGraph.Dart := hDartSum
      _ = ∑ C : G.ConnectedComponent, 2 * C.toSimpleGraph.edgeFinset.card := by
        apply Finset.sum_congr rfl
        intro C hC
        exact C.toSimpleGraph.dart_card_eq_twice_card_edges
  have hedge :
      G.edgeFinset.card =
        ∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card := by
    have hmul : 2 * G.edgeFinset.card =
        2 * (∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card) := by
      simpa [Finset.mul_sum] using hDarts
    omega
  have hlocal (C : G.ConnectedComponent) :
      C.toSimpleGraph.edgeFinset.card + 1 = Fintype.card C := by
    have htree : C.toSimpleGraph.IsTree :=
      ⟨C.connected_toSimpleGraph, hG.induce C.supp⟩
    exact htree.card_edgeFinset
  calc
    G.edgeFinset.card + Fintype.card G.ConnectedComponent =
        (∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card) +
          (∑ C : G.ConnectedComponent, 1) := by rw [hedge]; simp
    _ = ∑ C : G.ConnectedComponent, Fintype.card C := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro C hC
      exact hlocal C
    _ = Fintype.card V := hvertices.symm

theorem inducedEdgeCount_eq_edgeFinset_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  classical
  let W := {v : V // v ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)
  let P := Finset.univ.filter fun p : V × V =>
    p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2
  let Q := Finset.univ.filter fun p : W × W => H.Adj p.1 p.2
  have hPQ : P.card = Q.card := by
    apply Finset.card_bij
      (fun p hp =>
        (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
         ⟨p.2, (Finset.mem_filter.mp hp).2.2.1⟩))
    · intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [H] using (Finset.mem_filter.mp hp).2.2.2
    · intro p hp q hq h
      exact Prod.ext
        (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h))
    · intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases q with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha, hb, by simpa [H] using hq⟩
      · apply Prod.ext <;> rfl
  unfold inducedEdgeCount
  change P.card / 2 = (G.induce (S : Set V)).edgeFinset.card
  rw [hPQ]
  have hpair :
      2 * (G.induce (S : Set V)).edgeFinset.card = Q.card := by
    simpa [Q, W, H] using (G.induce (S : Set V)).two_mul_card_edgeFinset
  omega

private theorem induced_component_count_ge_met
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce (S : Set V)).ConnectedComponent] :
    (componentsMet G S).card ≤
      Fintype.card (G.induce (S : Set V)).ConnectedComponent := by
  classical
  let W := {v : V // v ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)
  let φ : H →g G := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      simpa [H] using hab
  }
  let f : H.ConnectedComponent → G.ConnectedComponent :=
    fun D => D.map φ
  have hsubset : componentsMet G S ⊆ Finset.univ.image f := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, hv, hvc⟩
    let D : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
    apply Finset.mem_image.mpr
    refine ⟨D, Finset.mem_univ D, ?_⟩
    change (H.connectedComponentMk ⟨v, hv⟩).map φ = C
    rw [← hvc]
    simp [φ]
  calc
    (componentsMet G S).card ≤ (Finset.univ.image f).card :=
      Finset.card_le_card hsubset
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card H.ConnectedComponent := by simp [H]

/-- The induced edges in any k-set of a forest are bounded by the quota. -/
theorem inducedEdgeCount_le_quota
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (k c : ℕ) (hq : quotaComponentCount G k c)
    (S : Finset V) (hS : S.card = k) :
    inducedEdgeCount G S ≤ k - c := by
  classical
  let W := {v : V // v ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)
  
  have hHacyc : H.IsAcyclic := by
    exact hG.induce (S : Set V)
  have hvertices : Fintype.card W = k := by
    simpa [W] using hS
  have hcompLower : c ≤ Fintype.card H.ConnectedComponent :=
    (quota_component_lower_bound G k c hq S hS).trans
      (induced_component_count_ge_met G S)
  have hforest := forest_edge_component_identity H hHacyc
  have hcount : inducedEdgeCount G S + Fintype.card H.ConnectedComponent = k := by
    calc
      inducedEdgeCount G S + Fintype.card H.ConnectedComponent =
          H.edgeFinset.card + Fintype.card H.ConnectedComponent := by
            rw [inducedEdgeCount_eq_edgeFinset_card G S]
      _ = Fintype.card W := hforest
      _ = k := hvertices
  omega

end ForestQuotaEndpoint


-- ForestEndpointIntegration.lean

namespace ForestQuotaEndpoint

/-- In an induced subforest, the edge count is vertices minus components. -/
theorem inducedEdgeCount_eq_of_component_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (S : Finset V) (k c : ℕ) (hS : S.card = k)
    (hcomp : Fintype.card (G.induce (S : Set V)).ConnectedComponent = c) :
    inducedEdgeCount G S = k - c := by
  classical
  let W := {v : V // v ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)
  have hforest := forest_edge_component_identity H (hG.induce (S : Set V))
  have hvertices : Fintype.card W = k := by simpa [W] using hS
  have hedges : inducedEdgeCount G S = H.edgeFinset.card :=
    inducedEdgeCount_eq_edgeFinset_card G S
  change Fintype.card H.ConnectedComponent = c at hcomp
  omega

/-- At quota zero, the empty vertex set attains the endpoint. -/
theorem quota_zero_attained
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (hq : quotaComponentCount G 0 c) :
    ∃ S : Finset V, S.card = 0 ∧ inducedEdgeCount G S = 0 - c := by
  classical
  have hc : c = 0 := by simpa [quotaComponentCount] using hq
  subst c
  refine ⟨∅, by simp, ?_⟩
  simp [inducedEdgeCount]

end ForestQuotaEndpoint



-- ForestFullProof.lean

namespace ForestQuotaEndpoint

/-- Passing to an induced vertex set preserves acyclicity. -/
theorem forest_induce_isAcyclic
    {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hG : G.IsAcyclic) : (G.induce (S : Set V)).IsAcyclic := by
  exact hG.induce (S : Set V)

/-- A general (not forest-specific) ceiling for the ordered-pair definition
of induced edge count. The sharper forest bound requires accounting for
connected components of the induced subgraph. -/
theorem inducedEdgeCount_le_square_div_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S ≤ S.card * S.card / 2 := by
  classical
  unfold inducedEdgeCount
  have hpair :
      (Finset.univ.filter fun p : V × V =>
        p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2).card ≤ (S ×ˢ S).card := by
    apply Finset.card_le_card
    intro p hp
    rcases p with ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product]
    exact ⟨hp.1, hp.2.1⟩
  calc
    _ ≤ (S ×ˢ S).card / 2 := Nat.div_le_div_right hpair
    _ = S.card * S.card / 2 := by simp

/-- The one-vertex case of the exact-size connected induced-subgraph lemma. -/
theorem exists_one_vertex_connected_induce
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = 1 ∧ (G.induce (S : Set V)).Connected := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine ⟨{v}, by simp, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, by simp⟩, ?_⟩
  intro w
  have hw : w = (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset V)) := by
    apply Subtype.ext
    exact Finset.mem_singleton.mp w.property
  subst w
  exact SimpleGraph.Reachable.refl _

/-- The full vertex set is connected when the original finite graph is. -/
theorem full_vertexset_connected_induce
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) :
    (G.induce (Set.univ : Set V)).Connected := by
  let f : V → {x // x ∈ (Set.univ : Set V)} := fun x => ⟨x, Set.mem_univ x⟩
  let hhom : G →g G.induce (Set.univ : Set V) :=
    { toFun := f, map_rel' := by
        intro a b hab
        simpa [f] using hab }
  have hf : Function.Surjective hhom := by
    intro y
    refine ⟨y.val, ?_⟩
    apply Subtype.ext
    simpa [hhom, f]
  exact hG.map hhom hf

private theorem exists_connected_induce_card_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      ∀ j, 1 ≤ j → j ≤ n → Fintype.card V = n →
        ∃ S : Finset V, S.card = j ∧ (G.induce (S : Set V)).Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hG j hj hjn hcard
    classical
    by_cases hEq : j = n
    · refine ⟨Finset.univ, ?_, ?_⟩
      · simpa using hcard.trans hEq.symm
      · rw [Finset.coe_univ]
        exact full_vertexset_connected_induce G hG
    · have hjlt : j < n := by omega
      have hnotSub : ¬ Subsingleton V := by
        intro hs
        have hle : Fintype.card V ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr hs
        omega
      letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hnotSub
      obtain ⟨v, hv⟩ :=
        hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      let W := {x : V // x ∈ ({v} : Set V)ᶜ}
      let H : SimpleGraph W := G.induce ({v} : Set V)ᶜ
      have hWcard : Fintype.card W + 1 = n := by
        dsimp [W]
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [Fintype.card_subtype_compl (fun x : V => x = v), hcard]
        simp
        omega
      have hjW : j ≤ Fintype.card W := by omega
      obtain ⟨T, hTcard, hTconn⟩ :=
        ih (Fintype.card W) (by omega) (G := H) hv j hj hjW rfl
      let S : Finset V := T.image Subtype.val
      have hScard : S.card = j := by
        dsimp [S]
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        exact hTcard
      let f : {x : W // x ∈ T} → {y : V // y ∈ S} := fun x =>
        ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
      have hf : Function.Surjective f := by
        intro y
        rcases Finset.mem_image.mp y.property with ⟨x, hx, hxy⟩
        refine ⟨⟨x, hx⟩, ?_⟩
        apply Subtype.ext
        exact hxy
      let hhom : H.induce (T : Set W) →g G.induce (S : Set V) :=
        { toFun := f, map_rel' := by
            intro a b hab
            simpa [H] using hab
        }
      refine ⟨S, hScard, ?_⟩
      exact hTconn.map hhom (by
        intro y
        rcases Finset.mem_image.mp y.property with ⟨x, hx, hxy⟩
        refine ⟨⟨x, hx⟩, ?_⟩
        change f ⟨x, hx⟩ = y
        apply Subtype.ext
        exact hxy)

/-- Every finite connected graph has a connected induced vertex set of each
positive size up to its number of vertices. -/
theorem connected_exists_induce_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (j : ℕ) (hj : 1 ≤ j) (hjV : j ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = j ∧ (G.induce (S : Set V)).Connected := by
  exact exists_connected_induce_card_aux (Fintype.card V)
    (G := G) hG j hj hjV rfl



/-- Distribute a total quota among finite capacities, using every index
positively and never exceeding its capacity. -/
theorem exists_positive_bounded_allocation
    {α : Type*} [DecidableEq α] (A : Finset α) (size : α → ℕ)
    (hsize : ∀ i ∈ A, 1 ≤ size i) (k : ℕ)
    (hcard : A.card ≤ k) (hquota : k ≤ ∑ i ∈ A, size i) :
    ∃ f : α → ℕ, (∀ i ∈ A, 1 ≤ f i ∧ f i ≤ size i) ∧
      ∑ i ∈ A, f i = k := by
  classical
  induction A using Finset.induction_on generalizing k with
  | empty =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · have hk : k = 0 := by simpa using hquota
        simp [hk]
  | @insert a A ha ih =>
      have hlow : A.card + 1 ≤ k := by
        simpa [Finset.card_insert_of_notMem ha] using hcard
      have hhigh : k ≤ size a + ∑ i ∈ A, size i := by
        simpa [Finset.sum_insert, ha] using hquota
      let r := if size a ≤ k - A.card then size a else k - A.card
      have hsumlo : A.card ≤ ∑ i ∈ A, size i := by
        calc
          A.card = ∑ _i ∈ A, 1 := by simp
          _ ≤ ∑ i ∈ A, size i := by
            apply Finset.sum_le_sum
            intro i hi
            exact hsize i (Finset.mem_insert_of_mem hi)
      have hrpos : 1 ≤ r := by
        by_cases hc : size a ≤ k - A.card
        · simp [r, hc, hsize a (Finset.mem_insert_self _ _)]
        · simp [r, hc]
          omega
      have hrle : r ≤ size a := by
        by_cases hc : size a ≤ k - A.card
        · simp [r, hc]
        · simp [r, hc]
          omega
      have hrestlo : A.card ≤ k - r := by
        by_cases hc : size a ≤ k - A.card
        · simp [r, hc]
          omega
        · have hcA : A.card ≤ k := by omega
          simpa [r, hc, Nat.sub_sub_self hcA]
      have hresthi : k - r ≤ ∑ i ∈ A, size i := by
        by_cases hc : size a ≤ k - A.card
        · simp [r, hc]
          omega
        · simp [r, hc]
          omega
      have hrleK : r ≤ k := by
        by_cases hc : size a ≤ k - A.card
        · simp [r, hc] <;> omega
        · simp [r, hc]
      obtain ⟨g, hg, hgsum⟩ :=
        ih (fun i hi => hsize i (Finset.mem_insert_of_mem hi))
          (k - r) hrestlo hresthi
      let f : α → ℕ := fun i => if i = a then r else g i
      have hsumrest : (∑ i ∈ A, f i) = ∑ i ∈ A, g i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hia : i ≠ a := by
          intro h
          exact ha (h ▸ hi)
        simp [f, hia]
      refine ⟨f, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [f, hrpos, hrle]
        · have hia : i ≠ a := by
            intro h
            exact ha (h ▸ hi)
          simpa [f, hia] using hg i hi
      · calc
          (∑ i ∈ insert a A, f i) = f a + ∑ i ∈ A, f i := by
            rw [Finset.sum_insert ha]
          _ = r + ∑ i ∈ A, g i := by simp [f, hsumrest]
          _ = k := by omega
/-- The support-filter definition of component size agrees with the
cardinality of the component's subtype of vertices. -/
theorem componentSize_eq_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    componentSize G C = @Fintype.card C (Fintype.ofFinite C) := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  have hcoe : (↑C : Set V) = C.supp := rfl
  have hbij :
      (Finset.univ.filter fun v : V => v ∈ C.supp).card =
        (Finset.univ : Finset C).card := by
    apply Finset.card_bij
      (fun v hv => (⟨v, by
        have hmem := (Finset.mem_filter.mp hv).2
        rw [← hcoe] at hmem
        exact hmem⟩ : C))
    · intro v hv
      exact Finset.mem_univ _
    · intro v hv w hw h
      exact congrArg Subtype.val h
    · intro c hc
      refine ⟨c.val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hcoe]
        exact c.property
      · apply Subtype.ext
        rfl
  change (Finset.univ.filter fun v : V => v ∈ C.supp).card =
    (Finset.univ : Finset C).card
  exact hbij

/-- A connected subset of any prescribed positive size can be chosen inside
one original connected component, and lifted back to the ambient vertices. -/
theorem connectedComponent_exists_induce_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (j : ℕ) (hj : 1 ≤ j) (hjC : j ≤ componentSize G C) :
    ∃ S : Finset V, S ⊆ Finset.univ.filter (fun v : V => v ∈ C.supp) ∧
      S.card = j ∧ (G.induce (S : Set V)).Connected := by
  classical
  have hcoe : (↑C : Set V) = C.supp := rfl
  letI : Fintype C := Fintype.ofFinite C
  obtain ⟨T, hTcard, hTconn⟩ :=
    connected_exists_induce_card C.toSimpleGraph C.connected_toSimpleGraph
      j hj (by rw [← componentSize_eq_card]; exact hjC)
  let S : Finset V := T.image Subtype.val
  have hScard : S.card = j := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hTcard
  have hSsub : S ⊆ Finset.univ.filter (fun v : V => v ∈ C.supp) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hcoe]
    exact x.property
  let f : {x : C // x ∈ T} → {y : V // y ∈ S} := fun x =>
    ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  let hhom : C.toSimpleGraph.induce (T : Set C) →g G.induce (S : Set V) :=
    { toFun := f, map_rel' := by
        intro a b hab
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph, f] using hab
        }
  refine ⟨S, hSsub, hScard, ?_⟩
  exact hTconn.map hhom (by
    intro y
    rcases Finset.mem_image.mp y.property with ⟨x, hx, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    change f ⟨x, hx⟩ = y
    apply Subtype.ext
    exact hxy)
/-- The positive-quota witness components can be filled by positive connected
pieces whose disjoint union has exactly the requested cardinality. Pieces in
distinct original components have no edges between them. -/
theorem quota_component_piece_union
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k c : ℕ)
    (hk : 0 < k) (hq : quotaComponentCount G k c) :
    ∃ A : Finset G.ConnectedComponent, A.card = c ∧
      ∃ pieces : G.ConnectedComponent → Finset V,
        (∀ C ∈ A,
          pieces C ⊆ Finset.univ.filter (fun v : V => v ∈ C.supp) ∧
          1 ≤ (pieces C).card ∧
          (G.induce (pieces C : Set V)).Connected) ∧
        (A.biUnion pieces).card = k ∧
        (∀ C ∈ A, ∀ D ∈ A, C ≠ D →
          ∀ u ∈ pieces C, ∀ v ∈ pieces D, ¬ G.Adj u v) ∧
        Fintype.card
          (G.induce ((A.biUnion pieces : Finset V) : Set V)).ConnectedComponent = c := by
  classical
  have hq' : 0 < c ∧
      (∃ A : Finset G.ConnectedComponent,
        A.card = c ∧ k ≤ componentMass G A) ∧
      (∀ A : Finset G.ConnectedComponent,
        A.card < c → componentMass G A < k) := by
    simpa [quotaComponentCount, hk.ne'] using hq
  rcases hq' with ⟨_, ⟨A, hAc, hAk⟩, hminimal⟩
  have hposComp : ∀ C : G.ConnectedComponent, 1 ≤ componentSize G C := by
    intro C
    letI : Fintype C := Fintype.ofFinite C
    obtain ⟨v, hv⟩ := C.nonempty_supp
    change v ∈ (C : Set V) at hv
    rw [componentSize_eq_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hmass_lower (B : Finset G.ConnectedComponent) :
      B.card ≤ componentMass G B := by
    rw [componentMass]
    calc
      B.card = ∑ _C ∈ B, 1 := by simp
      _ ≤ ∑ C ∈ B, componentSize G C := by
        apply Finset.sum_le_sum
        intro C hC
        exact hposComp C
  have hc_le : c ≤ k := by
    by_contra hnot
    have hklt : k < c := by omega
    obtain ⟨B, hBA, hBcard⟩ :=
      Finset.exists_subset_card_eq (show k ≤ A.card by omega)
    have hmin := hminimal B (by omega)
    have hlower := hmass_lower B
    omega
  have hallocQuota : k ≤ ∑ C ∈ A, componentSize G C := by
    simpa [componentMass] using hAk
  obtain ⟨alloc, halloc, hallocsum⟩ :=
    exists_positive_bounded_allocation A (componentSize G)
      (fun C hC => hposComp C) k (by rw [hAc]; exact hc_le) hallocQuota
  have hlocal :
      ∀ C ∈ A, ∃ T : Finset V,
        T ⊆ Finset.univ.filter (fun v : V => v ∈ C.supp) ∧
        T.card = alloc C ∧ (G.induce (T : Set V)).Connected := by
    intro C hC
    exact connectedComponent_exists_induce_card G C (alloc C)
      (halloc C hC).1 (halloc C hC).2
  let pieces : G.ConnectedComponent → Finset V :=
    fun C => if hC : C ∈ A then Classical.choose (hlocal C hC) else ∅
  have hpiecesEq : ∀ (C : G.ConnectedComponent) (hC : C ∈ A),
      pieces C = Classical.choose (hlocal C hC) := by
    intro C hC
    simp [pieces, hC]
  have hpiecesSub : ∀ C ∈ A,
      pieces C ⊆ Finset.univ.filter (fun v : V => v ∈ C.supp) := by
    intro C hC
    rw [hpiecesEq C hC]
    exact (Classical.choose_spec (hlocal C hC)).1
  have hpiecesCard : ∀ C ∈ A, (pieces C).card = alloc C := by
    intro C hC
    rw [hpiecesEq C hC]
    exact (Classical.choose_spec (hlocal C hC)).2.1
  have hpiecesConn : ∀ C ∈ A, (G.induce (pieces C : Set V)).Connected := by
    intro C hC
    rw [hpiecesEq C hC]
    exact (Classical.choose_spec (hlocal C hC)).2.2
  have hdisj : (A : Set G.ConnectedComponent).PairwiseDisjoint pieces := by
    intro C hC D hD hCD
    apply Finset.disjoint_left.mpr
    intro v hvC hvD
    have hvCsupp : v ∈ C.supp :=
      (Finset.mem_filter.mp (hpiecesSub C hC hvC)).2
    have hvDsupp : v ∈ D.supp :=
      (Finset.mem_filter.mp (hpiecesSub D hD hvD)).2
    have hsupp : Disjoint C.supp D.supp :=
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent G) hCD
    exact Set.disjoint_left.mp hsupp hvCsupp hvDsupp
  have hUnionCard : (A.biUnion pieces).card = k := by
    rw [Finset.card_biUnion hdisj]
    calc
      (∑ C ∈ A, (pieces C).card) = ∑ C ∈ A, alloc C := by
        apply Finset.sum_congr rfl
        intro C hC
        exact hpiecesCard C hC
      _ = k := hallocsum
  let S := A.biUnion pieces
  let H := G.induce (S : Set V)
  let hhom : H →g G :=
    { toFun := fun x => x.val
      map_rel' := by
        intro x y hxy
        exact hxy }
  have hmapA : ∀ K : SimpleGraph.ConnectedComponent H, (K.map hhom) ∈ A := by
    intro K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      rcases Finset.mem_biUnion.mp x.property with ⟨C, hC, hxC⟩
      have hxSupp : x.val ∈ C.supp :=
        (Finset.mem_filter.mp (hpiecesSub C hC hxC)).2
      have hxEq : G.connectedComponentMk x.val = C :=
        (C.mem_supp_iff x.val).1 hxSupp
      rw [SimpleGraph.ConnectedComponent.map_mk]
      exact hxEq ▸ hC
  let φ : SimpleGraph.ConnectedComponent H → {C : G.ConnectedComponent // C ∈ A} :=
    fun K => ⟨K.map hhom, hmapA K⟩
  have hφ_injective : Function.Injective φ := by
    intro K L hKL
    revert L hKL
    induction K using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      intro L
      induction L using SimpleGraph.ConnectedComponent.ind with
      | h y =>
        intro hxy
        have hxyComp : G.connectedComponentMk x.val = G.connectedComponentMk y.val := by
          simpa [φ, SimpleGraph.ConnectedComponent.map_mk, hhom] using
            congrArg Subtype.val hxy
        rcases Finset.mem_biUnion.mp x.property with ⟨C, hC, hxC⟩
        rcases Finset.mem_biUnion.mp y.property with ⟨D, hD, hyD⟩
        have hxEq : G.connectedComponentMk x.val = C :=
          (C.mem_supp_iff x.val).1
            ((Finset.mem_filter.mp (hpiecesSub C hC hxC)).2)
        have hyEq : G.connectedComponentMk y.val = D :=
          (D.mem_supp_iff y.val).1
            ((Finset.mem_filter.mp (hpiecesSub D hD hyD)).2)
        have hDC : D = C := by
          calc
            D = G.connectedComponentMk y.val := hyEq.symm
            _ = G.connectedComponentMk x.val := hxyComp.symm
            _ = C := hxEq
        have hyC : y.val ∈ pieces C := by
          rw [← hDC]
          exact hyD
        let J := G.induce (pieces C : Set V)
        let jhom : J →g H :=
          { toFun := fun z =>
              ⟨z.val, Finset.mem_biUnion.mpr ⟨C, hC, z.property⟩⟩
            map_rel' := by
              intro a b hab
              exact hab }
        let a : {v : V // v ∈ pieces C} := ⟨x.val, hxC⟩
        let b : {v : V // v ∈ pieces C} := ⟨y.val, hyC⟩
        have hreach : J.Reachable a b := (hpiecesConn C hC) a b
        have hreachH : H.Reachable (jhom a) (jhom b) := hreach.map jhom
        have ha : jhom a = x := by
          apply Subtype.ext
          rfl
        have hb : jhom b = y := by
          apply Subtype.ext
          rfl
        rw [ha, hb] at hreachH
        exact SimpleGraph.ConnectedComponent.sound hreachH
  have hφ_surjective : Function.Surjective φ := by
    intro C
    have hcardpos : 0 < (pieces C.val).card := by
      rw [hpiecesCard C.val C.property]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (halloc C.val C.property).1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcardpos
    have hvEq : G.connectedComponentMk v = C.val :=
      (C.val.mem_supp_iff v).1
        ((Finset.mem_filter.mp (hpiecesSub C.val C.property hv)).2)
    refine ⟨SimpleGraph.connectedComponentMk
      (G := H) ⟨v, Finset.mem_biUnion.mpr ⟨C.val, C.property, hv⟩⟩, ?_⟩
    apply Subtype.ext
    simpa [φ, SimpleGraph.ConnectedComponent.map_mk, hhom] using hvEq
  letI : Fintype (SimpleGraph.ConnectedComponent H) :=
    SimpleGraph.instFintypeConnectedComponent H
  letI : Fintype {C : G.ConnectedComponent // C ∈ A} := Fintype.ofFinite _
  let e : SimpleGraph.ConnectedComponent H ≃ {C : G.ConnectedComponent // C ∈ A} :=
    Equiv.ofBijective φ ⟨hφ_injective, hφ_surjective⟩
  have hcomponentCard : Fintype.card (SimpleGraph.ConnectedComponent H) = c := by
    calc
      Fintype.card (SimpleGraph.ConnectedComponent H) =
          Fintype.card {C : G.ConnectedComponent // C ∈ A} :=
        Fintype.card_congr e
      _ = A.card := by simp
      _ = c := hAc
  refine ⟨A, hAc, pieces, ?_, hUnionCard, ?_, ?_⟩
  · intro C hC
    refine ⟨hpiecesSub C hC, ?_, hpiecesConn C hC⟩
    rw [hpiecesCard C hC]
    exact (halloc C hC).1
  · intro C hC D hD hCD u hu v hv hadj
    have huC : u ∈ C.supp :=
      (Finset.mem_filter.mp (hpiecesSub C hC hu)).2
    have hvD : v ∈ D.supp :=
      (Finset.mem_filter.mp (hpiecesSub D hD hv)).2
    have hvC : v ∈ C.supp := (C.mem_supp_congr_adj hadj).mp huC
    have hsupp : Disjoint C.supp D.supp :=
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent G) hCD
    exact Set.disjoint_left.mp hsupp hvC hvD
  · simpa [H, S] using hcomponentCard
end ForestQuotaEndpoint


-- ForestFinal.lean

namespace ForestQuotaEndpoint

/-- The quota upper bound is attained by connected pieces in the minimum
number of original forest components. -/
theorem forest_quota_endpoint_full : ForestQuotaEndpointStatement := by
  intro V instF instD G instR k hk hG c hq
  classical
  constructor
  · intro S hS
    exact inducedEdgeCount_le_quota G hG k c hq S hS
  · by_cases hk0 : k = 0
    · subst k
      exact quota_zero_attained G c hq
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨A, hAc, pieces, hpieces, hcard, hnoedge, hcomp⟩ :=
        quota_component_piece_union G k c hkpos hq
      refine ⟨A.biUnion pieces, hcard, ?_⟩
      exact inducedEdgeCount_eq_of_component_count G hG (A.biUnion pieces)
        k c hcard hcomp

end ForestQuotaEndpoint

theorem solution : ForestQuotaEndpoint.ForestQuotaEndpointStatement :=
  ForestQuotaEndpoint.forest_quota_endpoint_full
