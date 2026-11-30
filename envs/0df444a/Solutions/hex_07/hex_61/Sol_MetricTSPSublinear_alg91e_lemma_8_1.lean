-- Prove2me | solution 1 for MetricTSPSublinear.alg91e_lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:41:33.22743+00:00
-- url     : https://prove2.me/submissions/291fd957-a061-4cd2-bcea-15ff16e9b867

import Mathlib
import Definitions.hex_16.hex_d6.Def_CombOpt_SpanningTree_Graph
import Definitions.hex_c7.hex_61.Def_CombOpt_SpanningTree_Graph_IsCircuit
import Definitions.hex_a7.hex_49.Def_CombOpt_SpanningTree_Graph_IsForest
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree
import Definitions.hex_fa.hex_6c.Def_CombOpt_SpanningTree_Graph_SpanConnected
import Definitions.hex_e9.hex_c5.Def_CombOpt_SpanningTree_Graph_Walk
import Definitions.hex_f3.hex_67.Def_CombOpt_SpanningTree_Graph_Walk_edges
import Definitions.hex_c2.hex_cd.Def_CombOpt_SpanningTree_Graph_Walk_support
import Definitions.hex_d9.hex_01.Def_DoublingMST_IsMSTOf
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_04.hex_18.Def_DoublingMST_completeGraph
import Definitions.hex_43.hex_fc.Def_DoublingMST_edgeCost
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_82.hex_40.Def_DoublingMST_treeWeight
import Definitions.hex_de.hex_56.Def_GraphMatching_basic
import Definitions.hex_21.hex_40.Def_KServer_tree_metric
import Definitions.hex_64.hex_e0.Def_MetricTSPSublinear_IsDominatedShortening
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Definitions.hex_01.hex_59.Def_MetricTSPSublinear_IsRootedMSF
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull
import Definitions.hex_96.hex_4c.Def_MetricTSPSublinear_rootedKruskalE
import Definitions.hex_44.hex_ba.Def_MetricTSPSublinear_runWithEstimate
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_12.hex_c5.Def_MetricTSP_graph_cost
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_46.hex_d3.Def_RandomGreedyMIS_basic
import Definitions.hex_d2.hex_15.Def_RandomGreedyMIS_matching
import Definitions.hex_7e.hex_47.Def_SublinearSteiner_Machine
import Definitions.hex_1f.hex_4d.Def_TreeCoverLB_WeightedTree
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Theorems.hex_fe.hex_62.Thm_MetricTSPSublinear_corollary_5_4
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality
import Theorems.hex_51.hex_4a.Thm_MetricTSPSublinear_lemma_4_3
import Theorems.hex_cd.hex_1f.Thm_MetricTSPSublinear_lemma_5_2
import Theorems.hex_92.hex_3b.Thm_MetricTSPSublinear_lemma_5_5
import Theorems.hex_a1.hex_36.Thm_MetricTSPSublinear_net_size_bound
import Theorems.hex_ee.hex_dc.Thm_MetricTSP_tour_of_connected
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be

section ASM0
-- from Solutions.C813.Tree

open scoped Classical

namespace MTSP813
open SimpleGraph MetricTSPSublinear

variable {n : ℕ}

abbrev graphOf (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

lemma pathEdges_subset (E : Finset (Sym2 (Fin n))) (u v : Fin n) : pathEdges E u v ⊆ E :=
  Finset.filter_subset _ _

lemma mem_pathEdges {E : Finset (Sym2 (Fin n))} {u v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ pathEdges E u v ↔
      e ∈ E ∧ ¬ (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Reachable u v := by
  unfold pathEdges; simp

lemma pathEdges_triangle (E : Finset (Sym2 (Fin n))) (u v w : Fin n) :
    pathEdges E u w ⊆ pathEdges E u v ∪ pathEdges E v w := by
  intro e he
  rw [mem_pathEdges] at he
  rw [Finset.mem_union, mem_pathEdges, mem_pathEdges]
  by_contra h
  push Not at h
  exact he.2 ((h.1 he.1).trans (h.2 he.1))

lemma reach_of_not_mem {E : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    ∀ {u v : Fin n} (q : (graphOf E).Walk u v), e ∉ q.edges →
      (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Reachable u v := by
  intro u v q
  induction q with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c h q ih =>
    intro he
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hadj : (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Adj a b := by
      rw [fromEdgeSet_adj] at h ⊢
      exact ⟨⟨h.1, fun h' => he.1 (h'.symm ▸ rfl)⟩, h.2⟩
    exact hadj.reachable.trans (ih he.2)

lemma pathEdges_subset_walk {E : Finset (Sym2 (Fin n))} {u v : Fin n} (q : (graphOf E).Walk u v) :
    ∀ e ∈ pathEdges E u v, e ∈ q.edges := by
  intro e he
  by_contra h
  exact (mem_pathEdges.mp he).2 (reach_of_not_mem q h)

lemma mem_pathEdges_of_path {E : Finset (Sym2 (Fin n))} (hac : (graphOf E).IsAcyclic) {u v : Fin n}
    (p : (graphOf E).Walk u v) (hp : p.IsPath) : ∀ e ∈ p.edges, e ∈ pathEdges E u v := by
  intro e he
  have heE : e ∈ E := by
    have := p.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  rw [mem_pathEdges]
  refine ⟨heE, ?_⟩
  rintro ⟨q⟩
  have hle : SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e}) ≤ graphOf E :=
    fromEdgeSet_mono Set.sdiff_subset
  let q' := q.bypass
  have hq' : q'.IsPath := q.bypass_isPath
  have heq : (⟨q'.mapLe hle, hq'.mapLe hle⟩ : (graphOf E).Path u v) = ⟨p, hp⟩ :=
    (hac.subsingleton_path u v).elim _ _
  have hmem : e ∈ (q'.mapLe hle).edges := by
    have := congrArg Subtype.val heq
    simp only at this
    rw [this]; exact he
  rw [Walk.edges_mapLe_eq_edges] at hmem
  have := q'.edges_subset_edgeSet hmem
  rw [edgeSet_fromEdgeSet] at this
  exact this.1.2 rfl

lemma walk_exit (F : Finset (Fin n)) {G : SimpleGraph (Fin n)} :
    ∀ {v x : Fin n} (p : G.Walk v x), v ∈ F → x ∉ F →
      ∃ b c, ∃ h : G.Adj b c, ∃ q : G.Walk v b, ∃ r : G.Walk c x,
        b ∈ F ∧ c ∉ F ∧ p = q.append (Walk.cons h r) := by
  intro v x p
  induction p with
  | nil => intro hv hx; exact absurd hv hx
  | @cons a y z h p ih =>
    intro ha hz
    by_cases hy : y ∈ F
    · obtain ⟨b, c, hbc, q, r, hb, hc, hp⟩ := ih hy hz
      exact ⟨b, c, hbc, Walk.cons h q, r, hb, hc, by rw [hp, Walk.cons_append]⟩
    · exact ⟨a, y, h, Walk.nil, p, ha, hy, by rw [Walk.nil_append]⟩

lemma exists_exit_edge {E : Finset (Sym2 (Fin n))} (hT : (graphOf E).IsTree) (F : Finset (Fin n))
    {v x : Fin n} (hv : v ∈ F) (hx : x ∉ F) :
    ∃ b c, b ∈ F ∧ c ∉ F ∧ s(b, c) ∈ E ∧ s(b, c) ∈ pathEdges E v x ∧
      pathEdges E v b ⊆ (pathEdges E v x).erase s(b, c) := by
  obtain ⟨p0⟩ := hT.connected.preconnected v x
  let p := p0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  obtain ⟨b, c, hbc, q, r, hb, hc, hpq⟩ := walk_exit F p hv hx
  have hedges : p.edges = q.edges ++ s(b, c) :: r.edges := by
    rw [hpq, Walk.edges_append, Walk.edges_cons]
  have hnd := hp.isTrail.edges_nodup
  rw [hedges] at hnd
  have hbcq : s(b, c) ∉ q.edges := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hm _ List.mem_cons_self rfl
  have hsub : ∀ e ∈ q.edges, e ∈ pathEdges E v x := fun e he =>
    mem_pathEdges_of_path hT.isAcyclic p hp e (by rw [hedges]; exact List.mem_append_left _ he)
  have hbcmem : s(b, c) ∈ pathEdges E v x :=
    mem_pathEdges_of_path hT.isAcyclic p hp _ (by rw [hedges]; simp)
  refine ⟨b, c, hb, hc, pathEdges_subset E v x hbcmem, hbcmem, ?_⟩
  intro e he
  have heq := pathEdges_subset_walk q e he
  rw [Finset.mem_erase]
  exact ⟨fun h => hbcq (h ▸ heq), hsub e heq⟩

lemma treeDist_triangle (E : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ) (hf : ∀ e ∈ E, 0 ≤ f e)
    (u v w : Fin n) : treeDist E f u w ≤ treeDist E f u v + treeDist E f v w := by
  unfold treeDist
  have h1 : ∑ e ∈ pathEdges E u w, f e ≤ ∑ e ∈ pathEdges E u v ∪ pathEdges E v w, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg (pathEdges_triangle E u v w) (fun e he _ => by
      rcases Finset.mem_union.mp he with h | h
      · exact hf e (pathEdges_subset E u v h)
      · exact hf e (pathEdges_subset E v w h))
  have h2 := Finset.sum_union_inter (s₁ := pathEdges E u v) (s₂ := pathEdges E v w) (f := f)
  have h3 : 0 ≤ ∑ e ∈ pathEdges E u v ∩ pathEdges E v w, f e :=
    Finset.sum_nonneg (fun e he => hf e (pathEdges_subset E u v (Finset.mem_inter.mp he).1))
  linarith

lemma treeDist_mono (E : Finset (Sym2 (Fin n))) {f g : Sym2 (Fin n) → ℝ} (h : ∀ e ∈ E, f e ≤ g e)
    (u v : Fin n) : treeDist E f u v ≤ treeDist E g u v :=
  Finset.sum_le_sum (fun e he => h e (pathEdges_subset E u v he))

lemma exit_bound {E : Finset (Sym2 (Fin n))} (hT : (graphOf E).IsTree) (F : Finset (Fin n))
    {v x : Fin n} (hv : v ∈ F) (hx : x ∉ F) (f : Sym2 (Fin n) → ℝ) (hf : ∀ e ∈ E, 0 ≤ f e) :
    ∃ b c, b ∈ F ∧ c ∉ F ∧ s(b, c) ∈ E ∧ treeDist E f v b + f s(b, c) ≤ treeDist E f v x := by
  obtain ⟨b, c, hb, hc, hE, hmem, hsub⟩ := exists_exit_edge hT F hv hx
  refine ⟨b, c, hb, hc, hE, ?_⟩
  unfold treeDist
  rw [← Finset.add_sum_erase _ _ hmem]
  have : ∑ e ∈ pathEdges E v b, f e ≤ ∑ e ∈ (pathEdges E v x).erase s(b, c), f e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ =>
      hf e (pathEdges_subset E v x (Finset.mem_of_mem_erase he)))
  linarith

end MTSP813

end ASM0


section ASM1
-- from Solutions.C813.Correct

open scoped Classical

namespace MTSP813

lemma correct_one {α : Type*} [Fintype α] (s : α → ℝ) (hs : ∀ e, 0 ≤ s e) (P : Finset α) (b : ℝ)
    (hb : 0 ≤ b) :
    ∃ s' : α → ℝ, (∀ e, 0 ≤ s' e) ∧ (∀ e, s' e ≤ s e) ∧ ∑ e ∈ P, s' e ≤ b ∧
      ∑ e, (s e - s' e) ≤ max 0 (∑ e ∈ P, s e - b) := by
  by_cases h : ∑ e ∈ P, s e ≤ b
  · exact ⟨s, hs, fun _ => le_rfl, h, by simp⟩
  · push Not at h
    set σ := ∑ e ∈ P, s e with hσ
    have hσpos : 0 < σ := lt_of_le_of_lt hb h
    have hq0 : 0 ≤ b / σ := div_nonneg hb hσpos.le
    have hq1 : b / σ ≤ 1 := (div_le_one hσpos).mpr h.le
    refine ⟨fun e => if e ∈ P then s e * (b / σ) else s e, ?_, ?_, ?_, ?_⟩
    · intro e; dsimp only; split_ifs
      · exact mul_nonneg (hs e) hq0
      · exact hs e
    · intro e; dsimp only; split_ifs
      · exact mul_le_of_le_one_right (hs e) hq1
      · exact le_rfl
    · have : ∑ e ∈ P, (if e ∈ P then s e * (b / σ) else s e) = ∑ e ∈ P, s e * (b / σ) :=
        Finset.sum_congr rfl (fun e he => by rw [if_pos he])
      rw [this, ← Finset.sum_mul, ← hσ, mul_div_cancel₀ _ hσpos.ne']
    · have h1 : ∑ e, (s e - if e ∈ P then s e * (b / σ) else s e) =
          ∑ e ∈ P, (s e - if e ∈ P then s e * (b / σ) else s e) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ P)
        intro e _ he; rw [if_neg he]; ring
      have h2 : ∑ e ∈ P, (s e - if e ∈ P then s e * (b / σ) else s e) = σ - b := by
        rw [Finset.sum_congr rfl (fun e he => by rw [if_pos he])]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hσ, mul_div_cancel₀ _ hσpos.ne']
      rw [h1, h2]; exact le_max_right _ _

lemma correct_all {α κ : Type*} [Fintype α] (c : α → ℝ) (hc : ∀ e, 0 ≤ c e) (P : κ → Finset α)
    (b : κ → ℝ) (K : Finset κ) (hb : ∀ k ∈ K, 0 ≤ b k) :
    ∃ s : α → ℝ, (∀ e, 0 ≤ s e) ∧ (∀ e, s e ≤ c e) ∧ (∀ k ∈ K, ∑ e ∈ P k, s e ≤ b k) ∧
      ∑ e, (c e - s e) ≤ ∑ k ∈ K, max 0 (∑ e ∈ P k, c e - b k) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨c, hc, fun _ => le_rfl, by simp, by simp⟩
  | @insert k K hk ih =>
    obtain ⟨s, hs0, hsc, hsK, hcost⟩ := ih (fun k' hk' => hb k' (Finset.mem_insert_of_mem hk'))
    obtain ⟨s', hs'0, hs's, hs'P, hcost'⟩ :=
      correct_one s hs0 (P k) (b k) (hb k (Finset.mem_insert_self k K))
    refine ⟨s', hs'0, fun e => (hs's e).trans (hsc e), ?_, ?_⟩
    · intro k' hk'
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · exact hs'P
      · exact (Finset.sum_le_sum (fun e _ => hs's e)).trans (hsK k' hk')
    · rw [Finset.sum_insert hk]
      have hsplit : ∑ e, (c e - s' e) = ∑ e, (c e - s e) + ∑ e, (s e - s' e) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun e _ => by ring)
      have hmono : max 0 (∑ e ∈ P k, s e - b k) ≤ max 0 (∑ e ∈ P k, c e - b k) := by
        apply max_le_max le_rfl
        linarith [Finset.sum_le_sum (fun e (_ : e ∈ P k) => hsc e)]
      linarith

end MTSP813

end ASM1


section ASM2
-- from Solutions.C813.Main

open scoped Classical

namespace MTSP813
open MetricTSPSublinear

variable {n : ℕ}

def insideEdges (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  E.filter (fun e => ∀ z ∈ e, z ∈ F)

def crossPairs (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => s(p.1, p.2) ∈ E ∧ p.1 ∈ F ∧ p.2 ∉ F)

def Admissible (d : Fin n → Fin n → ℝ) (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n)
    (lam r : ℝ) (t : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, e ∉ insideEdges E F → t e = 0) ∧
  (∀ e ∈ E, 0 ≤ t e ∧ t e ≤ DoublingMST.edgeCost d e) ∧
  (∀ u ∈ F, ∀ v ∈ F, treeDist E t u v ≤ d u v) ∧
  (∀ v ∈ F, ∀ x ∉ F, treeDist E t v o ≤ d v x) ∧
  (∀ v ∈ F, treeDist E t v o ≤ lam * r)

lemma edgeCost_mk (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (a b : Fin n) :
    DoublingMST.edgeCost d s(a, b) = d a b := by
  simp only [DoublingMST.edgeCost, Sym2.lift_mk, hsymm b a, min_self]

lemma insideEdges_subset (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : insideEdges E F ⊆ E :=
  Finset.filter_subset _ _

lemma sum_indicator_le_one {ι : Type*} [Fintype ι] (F : ι → Finset (Fin n))
    (hF : Pairwise fun j k => Disjoint (F j) (F k)) (a : Fin n) :
    ∑ j, (if a ∈ F j then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_one.mpr (fun j hj k hk => by
    by_contra hne
    exact Finset.disjoint_left.mp (hF hne) (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)

lemma crossPairs_injOn (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (crossPairs E F) := by
  intro p hp q hq hpq
  obtain ⟨-, -, hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, -, hq1, hq2⟩ := Finset.mem_filter.mp hq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ hp1) hq2

end MTSP813

end ASM2


section ASM3
-- from Solutions.C814.Tree

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

namespace RTree

variable (T : RTree V)

noncomputable def dist (m : V → ℕ) (u v : V) : ℕ := ∑ x ∈ symmDiff (T.anc u) (T.anc v), m x

variable {T}

lemma isAnc_refl (u : V) : T.IsAnc u u := ⟨0, rfl⟩

lemma isAnc_trans {x y u : V} (h1 : T.IsAnc x y) (h2 : T.IsAnc y u) : T.IsAnc x u := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact ⟨a + b, Function.iterate_add_apply _ _ _ _⟩

lemma isAnc_par (u : V) : T.IsAnc (T.par u) u := ⟨1, rfl⟩

lemma isAnc_of_par {x u : V} (h : T.IsAnc x (T.par u)) : T.IsAnc x u := isAnc_trans h (isAnc_par u)

lemma isAnc_par_of_succ {u x : V} {k : ℕ} (h : T.par^[k + 1] u = x) : T.par^[k] (T.par u) = x :=
  (Function.iterate_succ_apply _ _ _).symm.trans h

lemma isAnc_cases {x u : V} (h : T.IsAnc x u) : x = u ∨ T.IsAnc x (T.par u) := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => left; rfl
  | succ k => right; exact ⟨k, isAnc_par_of_succ rfl⟩

lemma iterate_root (k : ℕ) : T.par^[k] T.root = T.root := Function.iterate_fixed T.par_root k

lemma eq_root_of_isAnc_root {x : V} (h : T.IsAnc x T.root) : x = T.root := by
  obtain ⟨k, rfl⟩ := h; exact iterate_root k

lemma eq_root_of_isAnc_par {u : V} (h : T.IsAnc u (T.par u)) : u = T.root := by
  obtain ⟨k, hk⟩ := h
  have hk' : T.par^[k + 1] u = u := by rw [Function.iterate_succ_apply]; exact hk
  have hper : ∀ i, T.par^[(k + 1) * i] u = u := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply, hk', ih]
  obtain ⟨K, hK⟩ := T.reach u
  have hle : K ≤ (k + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos k)
  have := hper K
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hK, iterate_root] at this
  exact this.symm

lemma isAnc_antisymm {x u : V} (h1 : T.IsAnc x u) (h2 : T.IsAnc u x) : x = u := by
  rcases isAnc_cases h1 with h | h
  · exact h
  · have hu : u = T.root := eq_root_of_isAnc_par (isAnc_trans h2 h)
    subst hu; exact eq_root_of_isAnc_root h1

lemma isAnc_total {x y u : V} (hx : T.IsAnc x u) (hy : T.IsAnc y u) : T.IsAnc x y ∨ T.IsAnc y x := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rcases le_total a b with h | h
  · right; exact ⟨b - a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · left; exact ⟨a - b, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

lemma isAnc_par_of_ne {y x : V} (h : T.IsAnc y x) (hne : y ≠ x) : T.IsAnc y (T.par x) := by
  rcases isAnc_cases h with h | h
  · exact absurd h hne
  · exact h

lemma mem_anc {x u : V} : x ∈ T.anc u ↔ x ≠ T.root ∧ T.IsAnc x u := by simp [anc]

lemma anc_mono {x u : V} (h : T.IsAnc x u) : T.anc x ⊆ T.anc u := fun y hy => by
  rw [mem_anc] at hy ⊢; exact ⟨hy.1, isAnc_trans hy.2 h⟩

lemma mem_up {r u x : V} : x ∈ T.up r u ↔ x ≠ T.root ∧ T.IsAnc x u ∧ ¬ T.IsAnc x r := by
  unfold up; rw [Finset.mem_sdiff, mem_anc, mem_anc]; tauto

lemma up_self (r : V) : T.up r r = ∅ := Finset.sdiff_self _

lemma up_mono (r : V) {a b : V} (h : T.IsAnc a b) : T.up r a ⊆ T.up r b :=
  Finset.sdiff_subset_sdiff (anc_mono h) le_rfl

lemma isAnc_of_mem_up {r u x : V} (hr : T.IsAnc r u) (hx : x ∈ T.up r u) :
    T.IsAnc r x ∧ x ≠ r ∧ x ≠ T.root ∧ T.IsAnc x u := by
  rw [mem_up] at hx
  rcases isAnc_total hx.2.1 hr with h | h
  · exact absurd h hx.2.2
  · exact ⟨h, fun e => hx.2.2 (e ▸ isAnc_refl _), hx.1, hx.2.1⟩

lemma up_step {r u : V} (hr : T.IsAnc r u) (hu : u ≠ r) :
    u ≠ T.root ∧ T.IsAnc r (T.par u) ∧ T.up r u = insert u (T.up r (T.par u)) ∧
      u ∉ T.up r (T.par u) := by
  have hroot : u ≠ T.root := by
    rintro rfl; exact hu (eq_root_of_isAnc_root hr).symm
  have hpar : T.IsAnc r (T.par u) := isAnc_par_of_ne hr (Ne.symm hu)
  refine ⟨hroot, hpar, ?_, ?_⟩
  · ext x
    rw [Finset.mem_insert, mem_up, mem_up]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases isAnc_cases h2 with rfl | h2
      · left; rfl
      · right; exact ⟨h1, h2, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hroot, isAnc_refl _, fun h => hu (isAnc_antisymm h hr)⟩
      · exact ⟨h1, isAnc_of_par h2, h3⟩
  · rw [mem_up]; rintro ⟨-, h, -⟩; exact hroot (eq_root_of_isAnc_par h)

lemma up_split {r u x : V} (hr : T.IsAnc r u) (hx : x ∈ T.up r u) :
    T.up r u = (T.anc u \ T.anc x) ∪ T.up r x ∧ Disjoint (T.anc u \ T.anc x) (T.up r x) := by
  obtain ⟨hrx, -, -, hxu⟩ := isAnc_of_mem_up hr hx
  have h1 := anc_mono hrx
  have h2 := anc_mono hxu
  refine ⟨?_, ?_⟩
  · ext y; simp only [up, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy1, hy2⟩; by_cases hy : y ∈ T.anc x
      · right; exact ⟨hy, hy2⟩
      · left; exact ⟨hy1, hy⟩
    · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
      · exact ⟨hy1, fun h => hy2 (h1 h)⟩
      · exact ⟨h2 hy1, hy2⟩
  · rw [Finset.disjoint_left]; intro y hy hy'
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hy').1

lemma up_induction (r : V) {P : V → Prop} (h0 : P r)
    (hs : ∀ u, T.IsAnc r u → u ≠ r → P (T.par u) → P u) : ∀ u, T.IsAnc r u → P u := by
  intro u ⟨k, hk⟩
  induction k generalizing u with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact h0
  | succ k ih =>
    by_cases hu : u = r
    · subst hu; exact h0
    · exact hs u ⟨k + 1, hk⟩ hu (ih (T.par u) (isAnc_par_of_succ hk))

lemma first_entry (S : Finset V) {y v : V} (hy : y ∈ S) (hv : v ∉ S) (h : T.IsAnc y v) :
    ∃ z, T.IsAnc z v ∧ z ∉ S ∧ T.par z ∈ S ∧ T.IsAnc y (T.par z) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hy hv
  | succ k ih =>
    by_cases hp : T.par v ∈ S
    · exact ⟨v, isAnc_refl v, hv, hp, ⟨k, isAnc_par_of_succ hk⟩⟩
    · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ih hp (isAnc_par_of_succ hk)
      exact ⟨z, isAnc_of_par hz1, hz2, hz3, hz4⟩

lemma mem_of_upClosed {H : Finset V} (hH : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H) {x y : V}
    (hy : y ∈ H) (hxy : T.IsAnc x y) (hx : x ≠ T.root) : x ∈ H := by
  obtain ⟨k, hk⟩ := hxy
  induction k generalizing y with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact hy
  | succ k ih =>
    have hp : T.par y ≠ T.root := by
      intro h; apply hx; rw [← hk, Function.iterate_succ_apply, h, iterate_root]
    exact ih (hH y hy hp) (isAnc_par_of_succ hk)

noncomputable def att (T : RTree V) (H : Finset V) (u : V) : V :=
  T.par^[Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩)] u

lemma att_isAnc (H : Finset V) (u : V) : T.IsAnc (T.att H u) u := ⟨_, rfl⟩

lemma att_mem (H : Finset V) (u : V) : T.att H u ∈ H ∨ T.att H u = T.root :=
  Nat.find_spec (p := fun k => T.par^[k] u ∈ H ∨ T.par^[k] u = T.root) _

lemma not_mem_of_mem_up_att {H : Finset V} {u y : V} (hy : y ∈ T.up (T.att H u) u) : y ∉ H := by
  rw [mem_up] at hy
  obtain ⟨hyr, ⟨i, rfl⟩, hya⟩ := hy
  set k := Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩) with hk
  by_cases hik : k ≤ i
  · exfalso; apply hya
    refine ⟨i - k, ?_⟩
    change T.par^[i - k] (T.par^[k] u) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hik]
  · push Not at hik
    have := Nat.find_min (p := fun k => T.par^[k] u ∈ H ∨ T.par^[k] u = T.root) _ hik
    exact fun h => this (Or.inl h)

lemma att_unique {H : Finset V} {u r : V} (hr : T.IsAnc r u) (hrH : r ∈ H ∨ r = T.root)
    (hpath : ∀ y ∈ T.up r u, y ∉ H) : T.att H u = r := by
  set a := T.att H u
  have ha : T.IsAnc a u := att_isAnc H u
  rcases isAnc_total ha hr with h | h
  · by_contra hne
    have hrr : r ≠ T.root := by
      intro e; subst e; exact hne (eq_root_of_isAnc_root h)
    have hrH' : r ∈ H := hrH.resolve_right hrr
    refine not_mem_of_mem_up_att (T := T) (u := u) ?_ hrH'
    rw [mem_up]; exact ⟨hrr, hr, fun h' => hne (isAnc_antisymm h h')⟩
  · by_contra hne
    have har : a ≠ T.root := by
      intro e; rw [e] at h; exact hne (e.trans (eq_root_of_isAnc_root h).symm)
    have haH : a ∈ H := (att_mem (T := T) H u).resolve_right har
    refine hpath a ?_ haH
    rw [mem_up]; exact ⟨har, ha, fun h' => hne (isAnc_antisymm h' h)⟩

end RTree

end MTSP814E

end ASM3


section ASM4
-- from Solutions.C814.Union

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

lemma mem_segsOn {S : Finset V} {N : V → ℕ} {p : V × ℕ} : p ∈ segsOn S N ↔ p.1 ∈ S ∧ p.2 < N p.1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨hx, Finset.mem_range.mp hk⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨p.1, h.1, Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr h.2, rfl⟩⟩

lemma mem_segsOf {N : V → ℕ} {p : V × ℕ} : p ∈ segsOf N ↔ p.2 < N p.1 := by
  simp [segsOf, mem_segsOn]

lemma sum_segsOn {M : Type*} [AddCommMonoid M] (S : Finset V) (N : V → ℕ) (f : V × ℕ → M) :
    ∑ p ∈ segsOn S N, f p = ∑ x ∈ S, ∑ k ∈ Finset.range (N x), f (x, k) :=
  Finset.sum_finset_product _ S (fun x => Finset.range (N x)) (fun p => by simp [mem_segsOn])

namespace RTree

variable (T : RTree V)

variable {T}

lemma sum_up_step {r u : V} (hr : T.IsAnc r u) (hu : u ≠ r) (f : V → ℕ) :
    ∑ y ∈ T.up r u, f y = f u + ∑ y ∈ T.up r (T.par u), f y := by
  obtain ⟨-, -, heq, hnot⟩ := up_step hr hu
  rw [heq, Finset.sum_insert hnot]

lemma chain_search (r : V) (Δ : V → ℕ) :
    ∀ w, T.IsAnc r w → ∀ pos, pos < ∑ y ∈ T.up r w, Δ y →
      ∃ y ∈ T.up r w, ∑ z ∈ T.up r (T.par y), Δ z ≤ pos ∧
        pos < ∑ z ∈ T.up r (T.par y), Δ z + Δ y := by
  refine up_induction r ?_ ?_
  · intro pos h; rw [up_self] at h; simp at h
  · intro u hr hu ih pos h
    obtain ⟨-, hpar, heq, -⟩ := up_step hr hu
    rw [sum_up_step hr hu] at h
    by_cases hp : pos < ∑ y ∈ T.up r (T.par u), Δ y
    · obtain ⟨y, hy, h1, h2⟩ := ih pos hp
      exact ⟨y, by rw [heq]; exact Finset.mem_insert_of_mem hy, h1, h2⟩
    · push Not at hp
      exact ⟨u, by rw [heq]; exact Finset.mem_insert_self _ _, hp, by omega⟩

lemma pos_lt {r x x' : V} (N : V → ℕ) (hrx : T.IsAnc r x) (hxr : x ≠ r) (hrx' : T.IsAnc r x')
    (hx'r : x' ≠ r) (h : T.IsAnc x' x) (hne : x' ≠ x) {k k' : ℕ} (hk : k < N x) (hk' : k' < N x') :
    ∑ y ∈ T.up r x', N y - k' - 1 < ∑ y ∈ T.up r x, N y - k - 1 := by
  have h1 := sum_up_step hrx hxr N
  have h2 := sum_up_step hrx' hx'r N
  have h3 : ∑ y ∈ T.up r x', N y ≤ ∑ y ∈ T.up r (T.par x), N y :=
    Finset.sum_le_sum_of_subset (up_mono r (isAnc_par_of_ne h hne))
  omega

theorem union_bound (r : V) (W : Finset V) (hW : ∀ u ∈ W, T.IsAnc r u) (N c : V → ℕ)
    (hc : ∀ x, c x ≤ N x) :
    ((segsOf N).filter fun p => ∃ u ∈ W, p.1 ∈ T.up r u ∧
        ∑ y ∈ T.up r u, c y < T.segIdx N u p.1 p.2).card ≤
      ∑ x ∈ W.biUnion (T.up r), (N x - c x) := by
  set D := (segsOf N).filter fun p => ∃ u ∈ W, p.1 ∈ T.up r u ∧
        ∑ y ∈ T.up r u, c y < T.segIdx N u p.1 p.2 with hD
  set X := W.biUnion (T.up r) with hX
  set Δ : V → ℕ := fun x => N x - c x with hΔ
  set dep : V → ℕ := fun x => ∑ y ∈ T.up r x, N y with hdep
  set Tg := segsOn X Δ with hTg
  have hTgcard : Tg.card = ∑ x ∈ X, Δ x := by
    rw [Finset.card_eq_sum_ones, sum_segsOn]; simp
  have hcΔ : ∀ S : Finset V, ∑ y ∈ S, c y + ∑ y ∈ S, Δ y = ∑ y ∈ S, N y := by
    intro S; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by simp only [hΔ]; have := hc y; omega)
  have hΔN : ∀ S : Finset V, ∑ y ∈ S, Δ y ≤ ∑ y ∈ S, N y :=
    fun S => Finset.sum_le_sum (fun y _ => Nat.sub_le _ _)
  have hXr : ∀ y ∈ X, T.IsAnc r y := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.mp hy
    exact (isAnc_of_mem_up (hW u hu) hyu).1
  let good : V × ℕ → V × ℕ → Prop := fun p q =>
    q ∈ Tg ∧ ∑ z ∈ T.up r (T.par q.1), Δ z + q.2 = dep p.1 - p.2 - 1 ∧ p.1 ∈ T.up r q.1
  have hex : ∀ p ∈ D, ∃ q, good p q := by
    intro p hp
    obtain ⟨hpN, u, huW, hxu, hlt⟩ := Finset.mem_filter.mp hp
    rw [mem_segsOf] at hpN
    have hr := hW u huW
    obtain ⟨hrx, hxr, hxroot, hxu'⟩ := isAnc_of_mem_up hr hxu
    obtain ⟨hsplit, hdisj⟩ := up_split hr hxu
    have hdu : dep u = ∑ y ∈ T.anc u \ T.anc p.1, N y + dep p.1 := by
      simp only [hdep]; rw [hsplit, Finset.sum_union hdisj]
    have hdx : dep p.1 = N p.1 + dep (T.par p.1) := sum_up_step hrx hxr N
    have hcu : ∑ y ∈ T.up r u, c y + ∑ y ∈ T.up r u, Δ y = dep u := hcΔ _
    simp only [segIdx] at hlt
    have hpos : dep p.1 - p.2 - 1 < ∑ y ∈ T.up r u, Δ y := by omega
    obtain ⟨y, hyu, h1, h2⟩ := chain_search r Δ u hr _ hpos
    obtain ⟨hry, hyr, -, hyu'⟩ := isAnc_of_mem_up hr hyu
    refine ⟨(y, dep p.1 - p.2 - 1 - ∑ z ∈ T.up r (T.par y), Δ z), ?_, ?_, ?_⟩
    · rw [mem_segsOn]
      exact ⟨Finset.mem_biUnion.mpr ⟨u, huW, hyu⟩, show _ < Δ y by omega⟩
    · dsimp only; omega
    · have key : T.IsAnc p.1 y := by
        rcases isAnc_total hxu' hyu' with h | h
        · exact h
        · by_cases hyx : y = p.1
          · rw [hyx]; exact isAnc_refl _
          · exfalso
            have e1 := sum_up_step hry hyr Δ
            have e2 := hΔN (T.up r y)
            have e3 : ∑ z ∈ T.up r y, N z ≤ dep (T.par p.1) :=
              Finset.sum_le_sum_of_subset (up_mono r (isAnc_par_of_ne h hyx))
            omega
      exact mem_up.mpr ⟨hxroot, key, (mem_up.mp hxu).2.2⟩
  let f : V × ℕ → V × ℕ := fun p => if h : ∃ q, good p q then h.choose else p
  have hf : ∀ p ∈ D, good p (f p) := by
    intro p hp
    have h := hex p hp
    simp only [f, dif_pos h]
    exact h.choose_spec
  rw [← hTgcard]
  refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
  intro p hp p' hp' hpp
  obtain ⟨hq, he, hm⟩ := hf p hp
  obtain ⟨-, he', hm'⟩ := hf p' hp'
  rw [← hpp] at he' hm'
  have hpN := mem_segsOf.mp (Finset.mem_filter.mp hp).1
  have hpN' := mem_segsOf.mp (Finset.mem_filter.mp hp').1
  have hrq := hXr _ (mem_segsOn.mp hq).1
  obtain ⟨hrx, hxr, -, hxq⟩ := isAnc_of_mem_up hrq hm
  obtain ⟨hrx', hxr', -, hxq'⟩ := isAnc_of_mem_up hrq hm'
  have hpos : dep p.1 - p.2 - 1 = dep p'.1 - p'.2 - 1 := by omega
  by_cases hx : p.1 = p'.1
  · have : p.2 = p'.2 := by
      rw [← hx] at hpos hpN'
      simp only [hdep] at hpos
      have hdx : dep p.1 = N p.1 + dep (T.par p.1) := sum_up_step hrx hxr N
      simp only [hdep] at hdx
      omega
    exact Prod.ext hx this
  · exfalso
    rcases isAnc_total hxq hxq' with h | h
    · have := pos_lt N hrx' hxr' hrx hxr h hx hpN' hpN
      simp only [hdep] at hpos; omega
    · have := pos_lt N hrx hxr hrx' hxr' h (Ne.symm hx) hpN hpN'
      simp only [hdep] at hpos; omega

end RTree

end MTSP814E

end ASM4


section ASM5
-- from Solutions.C814.Correct

open scoped Classical

namespace MTSP814E

lemma correct_one_nat {α : Type*} [Fintype α] (s : α → ℕ) (P : Finset α) :
    ∀ b : ℕ, ∃ s' : α → ℕ, (∀ e, s' e ≤ s e) ∧ (∀ e ∉ P, s' e = s e) ∧ ∑ e ∈ P, s' e ≤ b ∧
      ∑ e, s e ≤ ∑ e, s' e + (∑ e ∈ P, s e - b) := by
  induction P using Finset.induction_on with
  | empty => intro b; exact ⟨s, fun _ => le_rfl, fun _ _ => rfl, by simp, by simp⟩
  | @insert a P ha ih =>
    intro b
    obtain ⟨s1, h1, h2, h3, h4⟩ := ih (b - min (s a) b)
    have hs1a : s1 a = s a := h2 a ha
    have hP : ∑ e ∈ P, Function.update s1 a (min (s a) b) e = ∑ e ∈ P, s1 e :=
      Finset.sum_congr rfl (fun e he => Function.update_of_ne (by rintro rfl; exact ha he) _ _)
    refine ⟨Function.update s1 a (min (s a) b), ?_, ?_, ?_, ?_⟩
    · intro e
      by_cases he : e = a
      · subst he; rw [Function.update_self]; exact min_le_left _ _
      · rw [Function.update_of_ne he]; exact h1 e
    · intro e he
      rw [Function.update_of_ne (by rintro rfl; exact he (Finset.mem_insert_self _ _))]
      exact h2 e (fun h => he (Finset.mem_insert_of_mem h))
    · rw [Finset.sum_insert ha, Function.update_self, hP]
      omega
    · have e1 : ∑ e, s1 e = s1 a + ∑ e ∈ Finset.univ.erase a, s1 e :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      have e2 : ∑ e, Function.update s1 a (min (s a) b) e =
          min (s a) b + ∑ e ∈ Finset.univ.erase a, s1 e := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl (fun e he => Function.update_of_ne (Finset.ne_of_mem_erase he) _ _)
      rw [Finset.sum_insert ha]
      omega

lemma correct_all_nat {α κ : Type*} [Fintype α] (c0 : α → ℕ) (P : κ → Finset α) (b : κ → ℕ)
    (K : Finset κ) :
    ∃ c : α → ℕ, (∀ e, c e ≤ c0 e) ∧ (∀ k ∈ K, ∑ e ∈ P k, c e ≤ b k) ∧
      ∑ e, c0 e ≤ ∑ e, c e + ∑ k ∈ K, (∑ e ∈ P k, c0 e - b k) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨c0, fun _ => le_rfl, by simp, by simp⟩
  | @insert k K hk ih =>
    obtain ⟨s, hs1, hs2, hs3⟩ := ih
    obtain ⟨s', h1, -, h2, h3⟩ := correct_one_nat s (P k) (b k)
    refine ⟨s', fun e => (h1 e).trans (hs1 e), ?_, ?_⟩
    · intro k' hk'
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · exact h2
      · exact (Finset.sum_le_sum (fun e _ => h1 e)).trans (hs2 k' hk')
    · rw [Finset.sum_insert hk]
      have : ∑ e ∈ P k, s e - b k ≤ ∑ e ∈ P k, c0 e - b k :=
        Nat.sub_le_sub_right (Finset.sum_le_sum (fun e _ => hs1 e)) _
      omega

end MTSP814E

end ASM5


section ASM6
-- from Solutions.C814.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E
open RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]

lemma mem_allSegs {N : ι → V → ℕ} {s : ι × V × ℕ} : s ∈ allSegs N ↔ s.2.2 < N s.1 s.2.1 := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact mem_segsOf.mp hp
  · intro h
    exact Finset.mem_biUnion.mpr ⟨s.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨s.2, mem_segsOf.mpr h, rfl⟩⟩

lemma sum_allSegs {M : Type*} [AddCommMonoid M] (N : ι → V → ℕ) (f : ι × V × ℕ → M) :
    ∑ s ∈ allSegs N, f s = ∑ j, ∑ p ∈ segsOf (N j), f (j, p) :=
  Finset.sum_finset_product _ _ _ (fun s => by simp [mem_allSegs, mem_segsOf])

lemma conflict_symm {T : RTree V} {d : V → V → ℝ} {σ : ℝ} {F : ι → Finset V} {o : ι → V}
    {N : ι → V → ℕ} (hsymm : ∀ u v, d u v = d v u) {s s' : ι × V × ℕ}
    (h : Conflict T d σ F o N s s') : Conflict T d σ F o N s' s := by
  obtain ⟨hne, u, hu, v, hv, hxu, hxv, hlt⟩ := h
  exact ⟨Ne.symm hne, v, hv, u, hu, hxv, hxu, by rw [hsymm, add_comm]; exact hlt⟩

def InD1 (T : RTree V) (F : ι → Finset V) (o : ι → V) (N c : ι → V → ℕ) (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (o s.1) u ∧
    ∑ y ∈ T.up (o s.1) u, c s.1 y < T.segIdx (N s.1) u s.2.1 s.2.2

def InD2 (T : RTree V) (H : Finset V) (F : ι → Finset V) (N : ι → V → ℕ) (m : V → ℕ)
    (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (T.att H u) u ∧
    ∑ y ∈ T.up (T.att H u) u, min (N s.1 y) (m y) < T.segIdx (N s.1) u s.2.1 s.2.2

lemma cast_sub_le {σ W : ℝ} (a b : ℕ) (h1 : σ * a ≤ W) (h2 : σ * b ≤ W) :
    σ * ((a - b : ℕ) : ℝ) ≤ W - σ * b := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, mul_sub]; linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; linarith

lemma clamp_le {σ W : ℝ} (a b : ℕ) (h1 : σ * a ≤ W) (h2 : σ * b ≤ W) :
    σ * ((a - min a b : ℕ) : ℝ) ≤ W - σ * b := by
  have : a - min a b = a - b := by omega
  rw [this]; exact cast_sub_le a b h1 h2

lemma sum_disj_le {S : ι → Finset V} (g : V → ℝ) (A : Finset V)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (hsub : ∀ j, S j ⊆ A) (hg : ∀ x ∈ A, 0 ≤ g x) :
    ∑ j, ∑ x ∈ S j, g x ≤ ∑ x ∈ A, g x := by
  rw [← Finset.sum_biUnion (fun i _ j _ hij => hS hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun j _ => hsub j)
    (fun x hx _ => hg x hx)

section Frag

variable {T : RTree V} {F : ι → Finset V} {o : ι → V} {H : Finset V}

lemma mem_up_att (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H) {r u x : V}
    (hx : x ∈ T.up r u) (hxH : x ∉ H) : x ∈ T.up (T.att H u) u := by
  obtain ⟨hxroot, hxu, -⟩ := mem_up.mp hx
  refine mem_up.mpr ⟨hxroot, hxu, fun h => ?_⟩
  rcases att_mem (T := T) H u with ha | ha
  · exact hxH (mem_of_upClosed hHup ha h hxroot)
  · rw [ha] at h; exact hxroot (eq_root_of_isAnc_root h)

end Frag

end MTSP814E

end ASM6


section ASM7
-- from Solutions.L811.Bridge

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree SimpleGraph

variable {n : ℕ}

def edgeOf (T : RTree (Fin n)) (x : Fin n) : Sym2 (Fin n) := s(x, T.par x)

noncomputable def edges (T : RTree (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase T.root).image (edgeOf T)

noncomputable def liftE (T : RTree (Fin n)) (f : Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ≠ T.root ∧ edgeOf T x = e), f x

variable {T : RTree (Fin n)}

lemma not_isAnc_par {x : Fin n} (hx : x ≠ T.root) : ¬ T.IsAnc x (T.par x) :=
  fun h => hx (eq_root_of_isAnc_par h)

lemma par_ne_self {x : Fin n} (hx : x ≠ T.root) : T.par x ≠ x :=
  fun h => not_isAnc_par hx ⟨0, h⟩

lemma edgeOf_injective : Function.Injective (edgeOf T) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · have hb : T.IsAnc b (T.par b) := ⟨1, by
      show T.par (T.par b) = b
      rw [← h1]; exact h2⟩
    have hbr := eq_root_of_isAnc_par hb
    rw [h1, hbr, T.par_root]

lemma mem_edges {e : Sym2 (Fin n)} : e ∈ edges T ↔ ∃ x, x ≠ T.root ∧ edgeOf T x = e := by
  simp [edges]

lemma edgeOf_mem {x : Fin n} (hx : x ≠ T.root) : edgeOf T x ∈ edges T := mem_edges.mpr ⟨x, hx, rfl⟩

lemma edgeOf_root_not_mem : edgeOf T T.root ∉ edges T := by
  rw [mem_edges]; rintro ⟨x, hx, h⟩; exact hx (edgeOf_injective h)

lemma isAnc_iff_par {x y : Fin n} (hy : y ≠ x) : T.IsAnc x y ↔ T.IsAnc x (T.par y) :=
  ⟨fun h => isAnc_par_of_ne h (Ne.symm hy), isAnc_of_par⟩

lemma reach_iter (S : Set (Sym2 (Fin n))) (u : Fin n) :
    ∀ k, (∀ i < k, T.par^[i] u ≠ T.root → edgeOf T (T.par^[i] u) ∈ S) →
      (fromEdgeSet S).Reachable u (T.par^[k] u) := by
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl _
  | succ k ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply']
    set z := T.par^[k] u
    by_cases hz : z = T.root
    · rw [hz, T.par_root]; rw [hz] at h1; exact h1
    · refine h1.trans (Adj.reachable ?_)
      rw [fromEdgeSet_adj]
      exact ⟨h k (by omega) hz, fun e => par_ne_self hz e.symm⟩

lemma reach_sep {x : Fin n} (hx : x ≠ T.root) (u v : Fin n) :
    (fromEdgeSet ((edges T : Set (Sym2 (Fin n))) \ {edgeOf T x})).Reachable u v ↔
      (T.IsAnc x u ↔ T.IsAnc x v) := by
  set G := fromEdgeSet ((edges T : Set (Sym2 (Fin n))) \ {edgeOf T x})
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hab q ih =>
      refine Iff.trans ?_ ih
      rw [fromEdgeSet_adj] at hab
      obtain ⟨⟨hE, hne⟩, -⟩ := hab
      obtain ⟨y, hy, hye⟩ := mem_edges.mp (show s(a, b) ∈ edges T from hE)
      have hyx : y ≠ x := by
        rintro rfl; exact hne (by rw [Set.mem_singleton_iff, hye])
      rcases Sym2.eq_iff.mp hye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isAnc_iff_par hyx
      · exact (isAnc_iff_par hyx).symm
  ·
    have key : ∀ w, (T.IsAnc x w → G.Reachable w x) ∧ (¬ T.IsAnc x w → G.Reachable w T.root) := by
      intro w
      refine ⟨fun ⟨k, hk⟩ => ?_, fun hw => ?_⟩
      · rw [← hk]
        refine reach_iter _ w k (fun i hi hr => ⟨edgeOf_mem hr, fun he => ?_⟩)
        have he' : T.par^[i] w = x := edgeOf_injective (Set.mem_singleton_iff.mp he)
        apply not_isAnc_par hx
        have h3 : T.par^[(k - i - 1).succ] (T.par^[i] w) = x := by
          rw [← Function.iterate_add_apply, show (k - i - 1).succ + i = k by omega]; exact hk
        rw [he', Function.iterate_succ_apply] at h3
        exact ⟨k - i - 1, h3⟩
      · obtain ⟨k, hk⟩ := T.reach w
        rw [← hk]
        refine reach_iter _ w k (fun i hi hr => ⟨edgeOf_mem hr, fun he => ?_⟩)
        have he' : T.par^[i] w = x := edgeOf_injective (Set.mem_singleton_iff.mp he)
        exact hw ⟨i, he'⟩
    intro h
    by_cases hu : T.IsAnc x u
    · exact ((key u).1 hu).trans ((key v).1 (h.mp hu)).symm
    · exact ((key u).2 hu).trans ((key v).2 (fun hv => hu (h.mpr hv))).symm

theorem isTree_edges (T : RTree (Fin n)) :
    (SimpleGraph.fromEdgeSet (edges T : Set (Sym2 (Fin n)))).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun u v => ?_, ⟨T.root⟩⟩
    have hr : ∀ w, (fromEdgeSet (edges T : Set (Sym2 (Fin n)))).Reachable w T.root := by
      intro w
      obtain ⟨k, hk⟩ := T.reach w
      rw [← hk]
      exact reach_iter _ w k (fun i _ hr => edgeOf_mem hr)
    exact (hr u).trans (hr v).symm
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    obtain ⟨hE, -⟩ := hab
    obtain ⟨y, hy, hye⟩ := mem_edges.mp (show s(a, b) ∈ edges T from hE)
    rw [isBridge_iff, deleteEdges, ← fromEdgeSet_sdiff, ← hye, reach_sep hy]
    have h1 : T.IsAnc y y := isAnc_refl y
    have h2 := not_isAnc_par (T := T) hy
    rcases Sym2.eq_iff.mp hye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · tauto
    · tauto

lemma mem_pathEdges_iff {u v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ pathEdges (edges T) u v ↔ e ∈ (symmDiff (T.anc u) (T.anc v)).image (edgeOf T) := by
  rw [MTSP813.mem_pathEdges, Finset.mem_image]
  constructor
  · rintro ⟨hE, hr⟩
    obtain ⟨x, hx, rfl⟩ := mem_edges.mp hE
    rw [reach_sep hx] at hr
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_symmDiff, mem_anc, mem_anc]
    tauto
  · rintro ⟨x, hxs, rfl⟩
    have hx : x ≠ T.root := by
      rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hxs
      rcases hxs with h | h
      · exact h.1.1
      · exact h.1.1
    refine ⟨edgeOf_mem hx, ?_⟩
    rw [reach_sep hx]
    rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hxs
    tauto

theorem pathEdges_eq (u v : Fin n) :
    pathEdges (edges T) u v = (symmDiff (T.anc u) (T.anc v)).image (edgeOf T) := by
  ext e; exact mem_pathEdges_iff

theorem treeDist_eq (g : Sym2 (Fin n) → ℝ) (u v : Fin n) :
    treeDist (edges T) g u v = ∑ x ∈ symmDiff (T.anc u) (T.anc v), g (edgeOf T x) := by
  unfold treeDist
  rw [pathEdges_eq, Finset.sum_image (fun a _ b _ h => edgeOf_injective h)]

lemma liftE_edgeOf (f : Fin n → ℝ) {x : Fin n} (hx : x ≠ T.root) : liftE T f (edgeOf T x) = f x := by
  unfold liftE
  rw [show Finset.univ.filter (fun y => y ≠ T.root ∧ edgeOf T y = edgeOf T x) = {x} by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact edgeOf_injective h
    · rintro rfl; exact ⟨hx, rfl⟩]
  simp

lemma mem_symmDiff_ne_root {u v x : Fin n} (hx : x ∈ symmDiff (T.anc u) (T.anc v)) : x ≠ T.root := by
  rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hx
  rcases hx with h | h
  · exact h.1.1
  · exact h.1.1

theorem treeDist_liftE (f : Fin n → ℝ) (u v : Fin n) :
    treeDist (edges T) (liftE T f) u v = distR T f u v := by
  rw [treeDist_eq]
  exact Finset.sum_congr rfl fun x hx => liftE_edgeOf f (mem_symmDiff_ne_root hx)

lemma sum_edges {M : Type*} [AddCommMonoid M] (g : Sym2 (Fin n) → M) :
    ∑ e ∈ edges T, g e = ∑ x ∈ Finset.univ.erase T.root, g (edgeOf T x) :=
  Finset.sum_image (fun _ _ _ _ h => edgeOf_injective h)

lemma symmDiff_anc_of_isAnc {r u : Fin n} (h : T.IsAnc r u) :
    symmDiff (T.anc u) (T.anc r) = T.anc u \ T.anc r :=
  symmDiff_of_ge (anc_mono h)

lemma symmDiff_anc_eq_up {r u : Fin n} (h : T.IsAnc r u) :
    symmDiff (T.anc u) (T.anc r) = T.up r u := by
  rw [symmDiff_anc_of_isAnc h]; ext y; simp [RTree.up]

lemma distR_up {r u : Fin n} (f : Fin n → ℝ) (h : T.IsAnc r u) :
    distR T f u r = ∑ x ∈ T.up r u, f x := by
  unfold distR; rw [symmDiff_anc_eq_up h]

lemma edgeCost_edgeOf (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (x : Fin n) :
    DoublingMST.edgeCost d (edgeOf T x) = d x (T.par x) :=
  MTSP813.edgeCost_mk d hsymm _ _

end MTSP811E

end ASM7


section ASM8
-- from Solutions.L811.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]

lemma tau_le {T : RTree (Fin n)} {d : Fin n → Fin n → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {F : ι → Finset (Fin n)}
    {o : ι → Fin n} {N : ι → Fin n → ℕ} {y : ι × Fin n × ℕ → ℝ} (hy : IsFracCover T d σ F o N y) :
    tau T d σ F o N ≤ σ * ∑ s ∈ allSegs N, y s := by
  unfold tau
  refine mul_le_mul_of_nonneg_left (csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩) hσ
  rintro _ ⟨z, hz, rfl⟩
  exact Finset.sum_nonneg fun s _ => (hz.1 s).1

lemma disc_le {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) : σ * (⌊a / σ⌋₊ : ℝ) ≤ a := by
  have h := Nat.floor_le (div_nonneg ha hσ.le)
  calc σ * (⌊a / σ⌋₊ : ℝ) ≤ σ * (a / σ) := mul_le_mul_of_nonneg_left h hσ.le
    _ = a := by field_simp

lemma lt_disc {σ : ℝ} (hσ : 0 < σ) (a : ℝ) : a < σ * (⌊a / σ⌋₊ : ℝ) + σ := by
  have h := Nat.lt_floor_add_one (a / σ)
  calc a = σ * (a / σ) := by field_simp
    _ < σ * ((⌊a / σ⌋₊ : ℝ) + 1) := mul_lt_mul_of_pos_left h hσ
    _ = _ := by ring

lemma dist_cast (T : RTree (Fin n)) (σ : ℝ) (m : Fin n → ℕ) (u v : Fin n) :
    distR T (fun x => σ * m x) u v = σ * (T.dist m u v : ℝ) := by
  unfold distR RTree.dist
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  congr <;> exact Subsingleton.elim _ _

end MTSP811E

end ASM8


section ASM9
-- from Solutions.GL.Tree

open scoped Classical

namespace MTSPGLE
open SimpleGraph

section TreeLem
variable {V : Type*} {G : SimpleGraph V}
lemma reach_or_reach_aux {a b : V} : ∀ (w t : V), G.Walk w t → t = a →
    (G.deleteEdges {s(a, b)}).Reachable w a ∨ (G.deleteEdges {s(a, b)}).Reachable w b := by
  intro w t p
  induction p with
  | nil => intro h; subst h; exact Or.inl (Reachable.refl _)
  | @cons u u' _ h p ih =>
    intro ht
    have ih := ih ht
    by_cases he : s(u, u') = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hadj : (G.deleteEdges {s(a, b)}).Adj u u' := by
        rw [deleteEdges_adj]; exact ⟨h, by simpa using he⟩
      rcases ih with h1 | h1
      · exact Or.inl (hadj.reachable.trans h1)
      · exact Or.inr (hadj.reachable.trans h1)

lemma reach_or_reach (hconn : G.Connected) {a b : V} (w : V) :
    (G.deleteEdges {s(a, b)}).Reachable w a ∨ (G.deleteEdges {s(a, b)}).Reachable w b := by
  obtain ⟨p⟩ := hconn.preconnected w a
  exact reach_or_reach_aux w a p rfl

lemma not_reach_of_adj (hac : G.IsAcyclic) {a b : V} (hadj : G.Adj a b) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
  isAcyclic_iff_forall_adj_isBridge.mp hac hadj

lemma mem_path_edges_iff (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (e : Sym2 V) : e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable u v := by
  classical
  constructor
  · intro he hR
    obtain ⟨q⟩ := hR
    let q' := q.toPath
    have hq'p : (q'.val.mapLe (G.deleteEdges_le {e})).IsPath := q'.property.mapLe _
    have heq : q'.val.mapLe (G.deleteEdges_le {e}) = p := by
      have := (hT.existsUnique_path u v).unique hq'p hp
      exact this
    rw [← heq, Walk.edges_mapLe_eq_edges] at he
    have := q'.val.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  · intro hR
    by_contra he
    exact hR ⟨p.toDeleteEdge e he⟩

lemma reach_iff_reach (hT : G.IsTree) {a b : V} (hadj : G.Adj a b) (x p q : V) :
    ((G.deleteEdges {s(a, b)}).Reachable x p ↔ (G.deleteEdges {s(a, b)}).Reachable x q) ↔
      (G.deleteEdges {s(a, b)}).Reachable p q := by
  set R := (G.deleteEdges {s(a, b)}).Reachable with hRdef
  have hab : ¬ R a b := not_reach_of_adj hT.isAcyclic hadj
  have hx := reach_or_reach hT.connected (a := a) (b := b) x
  have hp := reach_or_reach hT.connected (a := a) (b := b) p
  have hq := reach_or_reach hT.connected (a := a) (b := b) q
  constructor
  · intro h
    by_cases hxp : R x p
    · exact hxp.symm.trans (h.mp hxp)
    · have hxq : ¬ R x q := fun hh => hxp (h.mpr hh)
      rcases hx with hx | hx
      · have hpb : R p b := by
          rcases hp with hp | hp
          · exact absurd (hx.trans hp.symm) hxp
          · exact hp
        have hqb : R q b := by
          rcases hq with hq | hq
          · exact absurd (hx.trans hq.symm) hxq
          · exact hq
        exact hpb.trans hqb.symm
      · have hpa : R p a := by
          rcases hp with hp | hp
          · exact hp
          · exact absurd (hx.trans hp.symm) hxp
        have hqa : R q a := by
          rcases hq with hq | hq
          · exact hq
          · exact absurd (hx.trans hq.symm) hxq
        exact hpa.trans hqa.symm
  · intro h
    exact ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩

lemma exists_leaf_behind [Fintype V] [DecidableEq V] (hT : G.IsTree) {a b : V} (hadj : G.Adj a b) :
    ∃ c, (G.deleteEdges {s(a, b)}).Reachable b c ∧ ∀ y₁ y₂, G.Adj c y₁ → G.Adj c y₂ → y₁ = y₂ := by
  classical
  let s : Set ℕ := {k | ∃ (c : V) (q : G.Walk b c), q.IsPath ∧ a ∉ q.support ∧ q.length = k}
  have hfin : s.Finite := Set.Finite.subset (Set.finite_le_nat (Fintype.card V))
    (fun k ⟨_, q, hq, _, hk⟩ => hk ▸ le_of_lt hq.length_lt)
  have hb0 : (0 : ℕ) ∈ s := ⟨b, Walk.nil, Walk.IsPath.nil, by
    simp only [Walk.support_nil, List.mem_singleton]; exact hadj.ne, rfl⟩
  obtain ⟨k, ⟨c, q, hq, haq, hk⟩, hmax⟩ := hfin.exists_maximal ⟨0, hb0⟩
  have hext : ∀ y, G.Adj c y → y ∉ q.support → y ≠ a → False := by
    intro y hcy hy hya
    have hq2 : (q.concat hcy).IsPath := hq.concat hy hcy
    have hmem : (q.concat hcy).length ∈ s := ⟨y, q.concat hcy, hq2, by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton,
        not_or]
      exact ⟨haq, fun h => hya h.symm⟩, rfl⟩
    have := hmax hmem (by rw [Walk.length_concat, hk]; omega)
    rw [Walk.length_concat, hk] at this
    omega
  have hRq : (G.deleteEdges {s(a, b)}).Reachable b c := by
    refine ⟨q.toDeleteEdge (s(a, b)) ?_⟩
    intro hmem
    exact haq (q.fst_mem_support_of_mem_edges hmem)
  refine ⟨c, hRq, ?_⟩

  have hnb : ∀ y, G.Adj c y → y = (if c = b then a else q.penultimate) := by
    intro y hcy
    by_cases hcb : c = b
    · subst hcb
      rw [if_pos rfl]
      have hqnil : q = Walk.nil := (Walk.isPath_iff_nil.mp hq).eq_nil
      by_contra hya
      apply hext y hcy _ hya
      rw [hqnil, Walk.support_nil, List.mem_singleton]
      exact hcy.ne.symm
    · rw [if_neg hcb]
      by_cases hy : y ∈ q.support
      · exact hT.isAcyclic.eq_penultimate_of_adj_end hq hcy hy
      · by_cases hya : y = a
        · exfalso
          subst hya

          have hP : (Walk.cons hadj q).IsPath := hq.cons haq
          have h1 : (⟨Walk.cons hadj q, hP⟩ : G.Path y c) = Path.singleton hcy.symm :=
            (hT.isAcyclic.subsingleton_path y c).elim _ _
          have hlen := congrArg (fun P : G.Path y c => P.val.length) h1
          simp only [Walk.length_cons, Path.singleton_coe, Walk.length_cons, Walk.length_nil] at hlen
          have : q.length = 0 := by omega
          exact hcb (Walk.eq_of_length_eq_zero this).symm
        · exact absurd (hext y hcy hy hya) id
  intro y₁ y₂ h1 h2
  rw [hnb y₁ h1, hnb y₂ h2]

lemma exists_first_edge : ∀ {a b : V} (W : G.Walk a b), a ≠ b → ∃ z, G.Adj a z ∧ s(a, z) ∈ W.edges
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h, by simp⟩

end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)

lemma path_isPath (a b : X) : (T.path a b).IsPath :=
  (T.isTree.existsUnique_path a b).exists.choose_spec

lemma mem_path_edges (a b : X) (e : Sym2 X) :
    e ∈ (T.path a b).edges ↔ ¬ (T.G.deleteEdges {e}).Reachable a b :=
  mem_path_edges_iff T.isTree _ (path_isPath T a b) e

lemma path_edges_subset {a b : X} (W : T.G.Walk a b) {e : Sym2 X} (he : e ∈ (T.path a b).edges) :
    e ∈ W.edges := by
  by_contra h
  exact (mem_path_edges T a b e).mp he ⟨W.toDeleteEdge e h⟩

lemma dist_eq_sum [Fintype X] (a b : X) :
    T.dist a b = ∑ e ∈ T.G.edgeFinset, if e ∈ (T.path a b).edges then T.w e else 0 := by
  have hp := path_isPath T a b
  have h1 : T.dist a b = ((T.path a b).edges.map T.w).sum := by
    unfold TreeCoverLB.WeightedTree.dist KServer.walkWeight
    rw [Walk.edges, List.map_map]
    rfl
  rw [h1, ← List.sum_toFinset _ hp.isTrail.edges_nodup, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [List.mem_toFinset, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h => ⟨(T.path a b).edges_subset_edgeSet h, h⟩, fun h => h.2⟩

lemma dist_comm [Fintype X] (a b : X) : T.dist a b = T.dist b a := by
  rw [dist_eq_sum, dist_eq_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mem_path_edges, reachable_comm]

lemma dist_self [Fintype X] (a : X) : T.dist a a = 0 := by
  rw [dist_eq_sum]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [if_neg]
  rw [mem_path_edges]
  exact fun h => h (Reachable.refl _)

lemma sep_iff (r a b : X) {f : Sym2 X} (hf : f ∈ T.G.edgeSet) :
    ¬ ((¬ (T.G.deleteEdges {f}).Reachable r a) ↔ (¬ (T.G.deleteEdges {f}).Reachable r b)) ↔
      f ∈ (T.path a b).edges := by
  rw [mem_path_edges]
  induction f with
  | _ x y =>
    have := reach_iff_reach T.isTree (show T.G.Adj x y from hf) r a b
    tauto

lemma exists_leaf_side [Fintype X] (r : X) {f : Sym2 X} (hf : f ∈ T.G.edgeSet) :
    ∃ c, (∀ y₁ y₂, T.G.Adj c y₁ → T.G.Adj c y₂ → y₁ = y₂) ∧
      ¬ (T.G.deleteEdges {f}).Reachable r c := by
  induction f with
  | _ a' b' =>
    have hadj : T.G.Adj a' b' := hf
    have key : ∀ a b : X, T.G.Adj a b → s(a, b) = s(a', b') →
        (T.G.deleteEdges {s(a, b)}).Reachable r a → ∃ c, (∀ y₁ y₂, T.G.Adj c y₁ → T.G.Adj c y₂ → y₁ = y₂) ∧
          ¬ (T.G.deleteEdges {s(a', b')}).Reachable r c := by
      intro a b hab heq hra
      obtain ⟨c, hbc, hleaf⟩ := exists_leaf_behind T.isTree hab
      refine ⟨c, hleaf, fun hrc => ?_⟩
      rw [← heq] at hrc
      exact not_reach_of_adj T.isTree.isAcyclic hab (hra.symm.trans (hrc.trans hbc.symm))
    rcases reach_or_reach T.isTree.connected (a := a') (b := b') r with h | h
    · exact key a' b' hadj rfl h
    · exact key b' a' hadj.symm Sym2.eq_swap (by rw [Sym2.eq_swap]; exact h)

end WT

end MTSPGLE

end ASM9


section ASM10
-- from Solutions.CC.CellTree

open scoped Classical

namespace MTSPCC
open SimpleGraph TreeCoverLB

lemma dist_nonneg {X : Type*} [Fintype X] (T : WeightedTree X) (a b : X) : 0 ≤ T.dist a b := by
  rw [MTSPGLE.WT.dist_eq_sum]
  refine Finset.sum_nonneg (fun e he => ?_)
  split_ifs
  · exact T.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl 0

section PTree
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)

def graph : SimpleGraph (Fin (N + 1)) := SimpleGraph.fromRel (fun a b => a ≠ 0 ∧ par a = b)

noncomputable def wt (c : Fin (N + 1) → ℝ) (e : Sym2 (Fin (N + 1))) : ℝ :=
  ∑ x, if x ≠ 0 ∧ s(x, par x) = e then c x else 0

def anc (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (x : Fin (N + 1)) :
    List (Fin (N + 1)) :=
  if h : x = 0 then [] else x :: anc par hpar (par x)
termination_by x.val
decreasing_by exact hpar x h

include hpar

lemma anc_zero : anc par hpar 0 = [] := by rw [anc]; simp

lemma anc_of_ne {x : Fin (N + 1)} (hx : x ≠ 0) : anc par hpar x = x :: anc par hpar (par x) := by
  rw [anc, dif_neg hx]

lemma mem_anc {z x : Fin (N + 1)} (h : z ∈ anc par hpar x) : z ≠ 0 ∧ z ≤ x := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx, anc_zero] at h; simp at h
  · rw [anc_of_ne par hpar hx] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx, le_refl _⟩
    · obtain ⟨h1, h2⟩ := ih _ (hpar x hx) h
      exact ⟨h1, h2.trans (hpar x hx).le⟩

lemma adj_iff (a b : Fin (N + 1)) :
    (graph par).Adj a b ↔ (a ≠ 0 ∧ par a = b) ∨ (b ≠ 0 ∧ par b = a) := by
  simp only [graph, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (lt_irrefl a) (by have := hpar a h1; rwa [h2] at this)

lemma adj_par {x : Fin (N + 1)} (hx : x ≠ 0) : (graph par).Adj x (par x) :=
  (adj_iff par hpar _ _).mpr (Or.inl ⟨hx, rfl⟩)

lemma reach_zero (x : Fin (N + 1)) : (graph par).Reachable x 0 := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases hx : x = 0
  · rw [hx]
  · exact (adj_par par hpar hx).reachable.trans (ih _ (hpar x hx))

lemma s_ne {x z : Fin (N + 1)} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    s(x, par x) ≠ s(z, par z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hxz h1
  · have a := hpar x hx
    have b := hpar z hz
    rw [h2] at a
    rw [← h1] at b
    exact lt_asymm a b

lemma edgeFinset_eq : (graph par).edgeFinset =
    (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).image (fun x => s(x, par x)) := by
  ext e
  induction e with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, adj_iff par hpar, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨a, h1, rfl⟩
      · exact ⟨b, h1, Sym2.eq_swap⟩
    · rintro ⟨x, hx, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩

lemma card_edgeSet : Nat.card (graph par).edgeSet = N := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_eq par hpar, Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  · intro x hx z hz h
    by_contra hxz
    exact s_ne par hpar (by simpa using hx) (by simpa using hz) hxz h

lemma isTree : (graph par).IsTree :=
  isTree_iff_connected_and_card.mpr
    ⟨⟨fun a b => (reach_zero par hpar a).trans (reach_zero par hpar b).symm⟩, by
      rw [card_edgeSet par hpar]; simp⟩

noncomputable def ptree (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x) : WeightedTree (Fin (N + 1)) where
  G := graph par
  isTree := isTree par hpar
  w := wt par c
  w_nonneg := fun e _ => Finset.sum_nonneg (fun x _ => by
    split_ifs
    · exact hc x
    · exact le_refl 0)

lemma del_adj {x z : Fin (N + 1)} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    ((graph par).deleteEdges {s(z, par z)}).Adj x (par x) := by
  rw [deleteEdges_adj]
  exact ⟨adj_par par hpar hx, by simpa using s_ne par hpar hx hz hxz⟩

lemma reach_of_not_mem {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) (h : z ∉ anc par hpar x) :
    ((graph par).deleteEdges {s(z, par z)}).Reachable x 0 := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx]
  · rw [anc_of_ne par hpar hx, List.mem_cons, not_or] at h
    exact (del_adj par hpar hx hz (Ne.symm h.1)).reachable.trans (ih _ (hpar x hx) h.2)

lemma reach_of_mem {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) (h : z ∈ anc par hpar x) :
    ((graph par).deleteEdges {s(z, par z)}).Reachable x z := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx, anc_zero] at h; simp at h
  · by_cases hxz : x = z
    · rw [hxz]
    · rw [anc_of_ne par hpar hx, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hxz
      · exact (del_adj par hpar hx hz hxz).reachable.trans (ih _ (hpar x hx) h)

lemma sep {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) :
    ¬ ((graph par).deleteEdges {s(z, par z)}).Reachable 0 x ↔ z ∈ anc par hpar x := by
  constructor
  · intro h
    by_contra h'
    exact h (reach_of_not_mem par hpar hz x h').symm
  · intro h hr
    have h1 := reach_of_mem par hpar hz x h
    have h2 : z ∉ anc par hpar (par z) := fun hm =>
      absurd (mem_anc par hpar hm).2 (not_le.mpr (hpar z hz))
    have h3 := reach_of_not_mem par hpar hz (par z) h2
    exact MTSPGLE.not_reach_of_adj (isTree par hpar).isAcyclic (adj_par par hpar hz)
      (h1.symm.trans (hr.symm.trans h3.symm))

variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)

theorem ptree_dist (a b : Fin (N + 1)) : (ptree par hpar c hc).dist a b =
    ∑ z, if z ≠ 0 ∧ ¬ (z ∈ anc par hpar a ↔ z ∈ anc par hpar b) then c z else 0 := by
  rw [MTSPGLE.WT.dist_eq_sum]
  calc _ = ∑ f ∈ (ptree par hpar c hc).G.edgeFinset, ∑ z,
        if f ∈ ((ptree par hpar c hc).path a b).edges then
          (if z ≠ 0 ∧ s(z, par z) = f then c z else 0) else 0 := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        split_ifs
        · rfl
        · simp
    _ = _ := ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hz : z = 0
  · simp [hz]
  · rw [Finset.sum_eq_single (s(z, par z))]
    · have hsep := MTSPGLE.WT.sep_iff (ptree par hpar c hc) 0 a b (f := s(z, par z)) (adj_par par hpar hz)
      have e1 : ¬ ((ptree par hpar c hc).G.deleteEdges {s(z, par z)}).Reachable 0 a ↔
          z ∈ anc par hpar a := sep par hpar hz a
      have e2 : ¬ ((ptree par hpar c hc).G.deleteEdges {s(z, par z)}).Reachable 0 b ↔
          z ∈ anc par hpar b := sep par hpar hz b
      rw [e1, e2] at hsep
      have hzz : z ≠ 0 ∧ s(z, par z) = s(z, par z) := ⟨hz, rfl⟩
      rw [if_pos hzz]
      by_cases hm : s(z, par z) ∈ ((ptree par hpar c hc).path a b).edges
      · rw [if_pos hm, if_pos ⟨hz, hsep.mpr hm⟩]
      · rw [if_neg hm, if_neg (fun h => hm (hsep.mp h.2))]
    · intro f _ hf
      split_ifs with h1 h2
      · exact absurd h2.2.symm hf
      · rfl
      · rfl
    · intro h
      exact absurd (by rw [mem_edgeFinset]; exact adj_par par hpar hz) h

theorem ptree_dist_symmDiff (a b : Fin (N + 1)) : (ptree par hpar c hc).dist a b =
    ∑ z ∈ symmDiff (anc par hpar a).toFinset (anc par hpar b).toFinset, c z := by
  rw [ptree_dist, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, List.mem_toFinset]
  have ha := fun h => (mem_anc par hpar (z := z) (x := a) h).1
  have hb := fun h => (mem_anc par hpar (z := z) (x := b) h).1
  tauto

theorem ptree_weight : ∑ e ∈ (ptree par hpar c hc).G.edgeFinset, (ptree par hpar c hc).w e =
    ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0), c x := by
  rw [Finset.sum_filter]
  change ∑ e ∈ (ptree par hpar c hc).G.edgeFinset, wt par c e = _
  unfold wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : ∀ e, (x ≠ 0 ∧ s(x, par x) = e) ↔ s(x, par x) = e := fun e => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    simp only [this]
    rw [Finset.sum_ite_eq, if_pos, if_pos hx]
    rw [mem_edgeFinset]; exact adj_par par hpar hx

lemma ptree_leaf {x : Fin (N + 1)} (hx : x ≠ 0)
    (hleaf : ∀ y₁ y₂, (ptree par hpar c hc).G.Adj x y₁ → (ptree par hpar c hc).G.Adj x y₂ → y₁ = y₂) :
    ∀ z, z ≠ 0 → par z ≠ x := by
  intro z hz hzx
  have h1 : (graph par).Adj x (par x) := adj_par par hpar hx
  have h2 : (graph par).Adj x z := (adj_iff par hpar _ _).mpr (Or.inr ⟨hz, hzx⟩)
  have := hleaf _ _ h1 h2
  have a := hpar x hx
  have b := hpar z hz
  rw [this] at a
  rw [hzx] at b
  exact lt_asymm a b

end PTree

end MTSPCC

end ASM10


section ASM11
-- from Solutions.GL.Core

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB

variable {m : ℕ} (K : WeightedTree (Fin m)) {ι : Type*} (cellNodes : ι → Finset (Fin m))

def IsProj (P : ι) (x p : Fin m) : Prop :=
  p ∈ cellNodes P ∧ ∃ W : K.G.Walk x p, ∀ e ∈ W.edges, ¬ Inside cellNodes P e

noncomputable def proj (P : ι) (x : Fin m) : Fin m :=
  if h : ∃ p, IsProj K cellNodes P x p then h.choose else x

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
variable (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)

include hconn in

lemma path_inside {P : ι} {a b : Fin m} (ha : a ∈ cellNodes P) (hb : b ∈ cellNodes P) :
    ∀ e ∈ (K.path a b).edges, Inside cellNodes P e := by
  intro e he
  obtain ⟨W⟩ := hconn P ⟨a, ha⟩ ⟨b, hb⟩
  have he' := WT.path_edges_subset K (W.map (Embedding.induce _).toHom) he
  rw [Walk.edges_map, List.mem_map] at he'
  obtain ⟨e', -, rfl⟩ := he'
  intro z hz
  induction e' with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2

include hedge in
lemma inside_unique {e : Sym2 (Fin m)} (he : e ∈ K.G.edgeSet) {P R : ι}
    (hP : Inside cellNodes P e) (hR : Inside cellNodes R e) : P = R := by
  induction e with
  | _ a b =>
    obtain ⟨Q, -, hQ⟩ := hedge a b he
    rw [hQ P ⟨hP a (Sym2.mem_mk_left a b), hP b (Sym2.mem_mk_right a b)⟩,
      hQ R ⟨hR a (Sym2.mem_mk_left a b), hR b (Sym2.mem_mk_right a b)⟩]

include hconn in
lemma isProj_unique {P : ι} {x p p' : Fin m} (h : IsProj K cellNodes P x p)
    (h' : IsProj K cellNodes P x p') : p = p' := by
  obtain ⟨hp, W, hW⟩ := h
  obtain ⟨hp', W', hW'⟩ := h'
  by_contra hne
  obtain ⟨z, -, hz⟩ := exists_first_edge (K.path p p') hne
  have hin := path_inside K cellNodes hconn hp hp' _ hz
  have := WT.path_edges_subset K (W.reverse.append W') hz
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at this
  rcases this with h1 | h1
  · exact hW _ h1 hin
  · exact hW' _ h1 hin

lemma exists_isProj_aux {P : ι} : ∀ {x r : Fin m} (_ : K.G.Walk x r), r ∈ cellNodes P →
    ∃ p, IsProj K cellNodes P x p := by
  intro x r W
  induction W with
  | nil => intro hr; exact ⟨_, hr, Walk.nil, by simp⟩
  | @cons x y r h W ih =>
    intro hr
    obtain ⟨p, hp, W', hW'⟩ := ih hr
    by_cases hx : x ∈ cellNodes P
    · exact ⟨x, hx, Walk.nil, by simp⟩
    · refine ⟨p, hp, Walk.cons h W', ?_⟩
      intro e he hin
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hx (hin x (Sym2.mem_mk_left _ _))
      · exact hW' e he hin

lemma proj_spec {P : ι} (hP : (cellNodes P).Nonempty) (x : Fin m) :
    IsProj K cellNodes P x (proj K cellNodes P x) := by
  have h : ∃ p, IsProj K cellNodes P x p := by
    obtain ⟨r, hr⟩ := hP
    obtain ⟨W⟩ := K.isTree.connected.preconnected x r
    exact exists_isProj_aux K cellNodes W hr
  unfold proj
  rw [dif_pos h]
  exact h.choose_spec

include hconn in
lemma proj_of_mem {P : ι} {x : Fin m} (hx : x ∈ cellNodes P) : proj K cellNodes P x = x :=
  isProj_unique K cellNodes hconn (proj_spec K cellNodes ⟨x, hx⟩ x) ⟨hx, Walk.nil, by simp⟩

omit hconn in
lemma proj_mem {P : ι} (hP : (cellNodes P).Nonempty) (x : Fin m) :
    proj K cellNodes P x ∈ cellNodes P :=
  (proj_spec K cellNodes hP x).1

include hconn hedge in

lemma proj_eq_of_mem {P₀ P : ι} (hne : P₀ ≠ P) (hP : (cellNodes P).Nonempty) {x y : Fin m}
    (hx : x ∈ cellNodes P₀) (hy : y ∈ cellNodes P₀) :
    proj K cellNodes P x = proj K cellNodes P y := by
  obtain ⟨hp, W, hW⟩ := proj_spec K cellNodes hP y
  refine isProj_unique K cellNodes hconn (proj_spec K cellNodes hP x) ⟨hp, (K.path x y).append W, ?_⟩
  intro e he hin
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with he | he
  · exact hne (inside_unique K cellNodes hedge ((K.path x y).edges_subset_edgeSet he)
      (path_inside K cellNodes hconn hx hy e he) hin)
  · exact hW e he hin

include hconn hedge in

lemma proj_isPort {P R : ι} (hRP : R ≠ P) (hP : (cellNodes P).Nonempty) {x : Fin m}
    (hx : x ∈ cellNodes R) : IsPort cellNodes P (proj K cellNodes P x) := by
  by_cases hxP : x ∈ cellNodes P
  · rw [proj_of_mem K cellNodes hconn hxP]
    exact ⟨hxP, R, hRP, hx⟩
  · obtain ⟨hp, W, hW⟩ := proj_spec K cellNodes hP x
    have hne : proj K cellNodes P x ≠ x := fun h => hxP (h ▸ hp)
    obtain ⟨z, hz, hzW⟩ := exists_first_edge W.reverse hne
    rw [Walk.edges_reverse, List.mem_reverse] at hzW
    have hzP : z ∉ cellNodes P := by
      intro hzP
      apply hW _ hzW
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hp
      · exact hzP
    obtain ⟨Q, hQ, -⟩ := hedge _ _ hz
    exact ⟨hp, Q, fun h => hzP (h ▸ hQ.2), hQ.1⟩

include hconn in

lemma path_proj {P : ι} (hP : (cellNodes P).Nonempty) (x y : Fin m) {e : Sym2 (Fin m)}
    (he : e ∈ (K.path (proj K cellNodes P x) (proj K cellNodes P y)).edges) :
    Inside cellNodes P e ∧ e ∈ (K.path x y).edges := by
  obtain ⟨hpx, Wx, hWx⟩ := proj_spec K cellNodes hP x
  obtain ⟨hpy, Wy, hWy⟩ := proj_spec K cellNodes hP y
  have hin := path_inside K cellNodes hconn hpx hpy e he
  refine ⟨hin, ?_⟩
  rw [WT.mem_path_edges] at he ⊢
  intro hxy
  apply he
  have h1 : (K.G.deleteEdges {e}).Reachable x (proj K cellNodes P x) :=
    ⟨Wx.toDeleteEdge e (fun h => hWx e h hin)⟩
  have h2 : (K.G.deleteEdges {e}).Reachable y (proj K cellNodes P y) :=
    ⟨Wy.toDeleteEdge e (fun h => hWy e h hin)⟩
  exact h1.symm.trans (hxy.trans h2)

include hconn hedge in

lemma sum_dist_proj_le [Fintype ι] (hne : ∀ P, (cellNodes P).Nonempty) (x y : Fin m) :
    ∑ P, K.dist (proj K cellNodes P x) (proj K cellNodes P y) ≤ K.dist x y := by
  simp only [WT.dist_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [mem_edgeFinset] at he
  by_cases h : ∃ P₀, e ∈ (K.path (proj K cellNodes P₀ x) (proj K cellNodes P₀ y)).edges
  · obtain ⟨P₀, hP₀⟩ := h
    obtain ⟨hin₀, hxy⟩ := path_proj K cellNodes hconn (hne P₀) x y hP₀
    rw [Finset.sum_eq_single P₀, if_pos hP₀, if_pos hxy]
    · intro P _ hP
      rw [if_neg]
      intro hP'
      exact hP (inside_unique K cellNodes hedge he
        (path_proj K cellNodes hconn (hne P) x y hP').1 hin₀)
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at h
    simp only [h, if_false, Finset.sum_const_zero]
    split_ifs
    · exact K.w_nonneg e he
    · exact le_refl 0

include hconn hedge in

lemma exists_leaf_proj {P : ι} {p : Fin m} (hport : IsPort cellNodes P p)
    (hcellEdge : ∀ R, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes R ∧ b ∈ cellNodes R) :
    ∃ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) ∧ c ∉ cellNodes P ∧
      proj K cellNodes P c = p := by
  obtain ⟨hp, R, hRP, hpR⟩ := hport
  obtain ⟨a, b, hab, ha, hb⟩ := hcellEdge R

  have hz : ∃ z, K.G.Adj p z ∧ z ∈ cellNodes R := by
    by_cases hpa : p = a
    · exact ⟨b, hpa ▸ hab, hb⟩
    · obtain ⟨z, hz, hzp⟩ := exists_first_edge (K.path p a) hpa
      exact ⟨z, hz, path_inside K cellNodes hconn hpR ha _ hzp z (Sym2.mem_mk_right _ _)⟩
  obtain ⟨z, hpz, hzR⟩ := hz
  have hzP : z ∉ cellNodes P := by
    intro hzP
    exact hRP (inside_unique K cellNodes hedge (e := s(p, z)) (K.G.mem_edgeSet.mpr hpz)
      (fun w hw => by rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> assumption)
      (fun w hw => by rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> assumption))
  have noP : ∀ y, (K.G.deleteEdges {s(p, z)}).Reachable z y → y ∉ cellNodes P := by
    intro y hy hyP
    have h1 : s(p, z) ∉ (K.path y p).edges := fun h =>
      hzP (path_inside K cellNodes hconn hyP hp _ h z (Sym2.mem_mk_right _ _))
    have h2 : (K.G.deleteEdges {s(p, z)}).Reachable y p := by
      by_contra hh
      exact h1 ((WT.mem_path_edges K y p _).mpr hh)
    exact not_reach_of_adj K.isTree.isAcyclic hpz (hy.trans h2).symm
  obtain ⟨c, hzc, hleaf⟩ := exists_leaf_behind K.isTree hpz
  refine ⟨c, hleaf, noP c hzc, ?_⟩
  obtain ⟨Wd⟩ := hzc.symm
  have hfree : ∀ e ∈ ((Wd.mapLe (K.G.deleteEdges_le _)).concat hpz.symm).edges,
      ¬ Inside cellNodes P e := by
    intro e he hin
    rw [Walk.edges_concat, Walk.edges_mapLe_eq_edges, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · induction e with
      | _ e₁ e₂ =>
        have hs := Wd.fst_mem_support_of_mem_edges he
        exact noP e₁ (hzc.trans ⟨Wd.takeUntil e₁ hs⟩) (hin e₁ (Sym2.mem_mk_left _ _))
    · exact hzP (hin z (Sym2.mem_mk_left _ _))
  exact isProj_unique K cellNodes hconn (proj_spec K cellNodes ⟨p, hp⟩ c) ⟨hp, _, hfree⟩

end Hyp

end MTSPGLE

end ASM11


section ASM12
-- from Solutions.GL.Glue

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) {mm : ι → ℕ}
  (t : ∀ P, WeightedTree (Fin (mm P))) (ev : ∀ P, Fin n → Fin (mm P)) (ep : ∀ P, Fin m → Fin (mm P))

noncomputable def anchor (P : ι) (v : Fin n) : Fin (mm P) :=
  if cell v = P then ev P v else ep P (proj K cellNodes P (q v))

noncomputable def sideCut (v₀ : Fin n) (P : ι) (f : Sym2 (Fin (mm P))) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ ((t P).G.deleteEdges {f}).Reachable
    (anchor K q cellNodes cell ev ep P v₀) (anchor K q cellNodes cell ev ep P v))

noncomputable def dualY [Fintype ι] (v₀ : Fin n) (A : Finset (Fin n)) : ℝ :=
  ∑ P, ∑ f ∈ (t P).G.edgeFinset, if sideCut K q cellNodes cell t ev ep v₀ P f = A then (t P).w f else 0

lemma sum_dualY [Fintype ι] (v₀ : Fin n) :
    ∑ A, dualY K q cellNodes cell t ev ep v₀ A = ∑ P, ∑ f ∈ (t P).G.edgeFinset, (t P).w f := by
  unfold dualY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

lemma sep_dualY [Fintype ι] (v₀ u v : Fin n) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))),
        dualY K q cellNodes cell t ev ep v₀ A =
      ∑ P, (t P).dist (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) := by
  unfold dualY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_comm, WT.dist_eq_sum]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [Finset.sum_ite_eq]
  rw [mem_edgeFinset] at hf
  have hsep := WT.sep_iff (t P) (anchor K q cellNodes cell ev ep P v₀)
    (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) hf
  have : sideCut K q cellNodes cell t ev ep v₀ P f ∈
      Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))) ↔
      f ∈ ((t P).path (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v)).edges := by
    rw [← hsep]
    simp [sideCut]
  by_cases h : f ∈ ((t P).path (anchor K q cellNodes cell ev ep P u)
      (anchor K q cellNodes cell ev ep P v)).edges
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
  (hleafT : ∀ P c, (∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev P v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep P p = c))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
  (h9a : ∀ P u v, cell u = P → cell v = P → (t P).dist (ev P u) (ev P v) ≤ d u v)
  (h9b : ∀ P v p, cell v = P → IsPort cellNodes P p → (t P).dist (ev P v) (ep P p) ≤ K.dist (q v) p)
  (h9c : ∀ P p p', IsPort cellNodes P p → IsPort cellNodes P p' →
      (t P).dist (ep P p) (ep P p') ≤ K.dist p p')

lemma cell_nonempty (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (P : ι) : (cellNodes P).Nonempty := by
  obtain ⟨a, -, -, ha, -⟩ := hcellEdge P
  exact ⟨a, ha⟩

include hconn hedge hcellEdge hcell hleafK hleafT in

lemma leaf_anchor (P : ι) (c : Fin (mm P))
    (hc : ∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) :
    ∃ v, anchor K q cellNodes cell ev ep P v = c := by
  rcases hleafT P c hc with ⟨v, hv, hvc⟩ | ⟨p, hp, hpc⟩
  · exact ⟨v, by rw [anchor, if_pos hv, hvc]⟩
  · obtain ⟨c', hleaf, hc'P, hproj⟩ := exists_leaf_proj K cellNodes hconn hedge hp hcellEdge
    obtain ⟨s, hs⟩ := hleafK c' hleaf
    have hsP : cell s ≠ P := by
      intro h
      have := hcell s
      rw [h, hs] at this
      exact hc'P this
    exact ⟨s, by rw [anchor, if_neg hsP, hs, hproj, hpc]⟩

include hconn hedge hcellEdge hcell hq h9a h9b h9c in

lemma sum_anchor_le [Fintype ι] (u v : Fin n) :
    ∑ P, (t P).dist (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) ≤
      d u v := by
  have hne := cell_nonempty K cellNodes hcellEdge
  by_cases huv : cell u = cell v
  · rw [Finset.sum_eq_single (cell u)]
    · rw [anchor, anchor, if_pos rfl, if_pos huv.symm]
      exact h9a _ u v rfl huv.symm
    · intro P _ hP
      rw [anchor, anchor, if_neg (Ne.symm hP), if_neg (huv ▸ Ne.symm hP),
        proj_eq_of_mem K cellNodes hconn hedge (Ne.symm hP) (hne P) (hcell u) (huv ▸ hcell v),
        WT.dist_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine le_trans ?_ (le_trans (sum_dist_proj_le K cellNodes hconn hedge hne (q u) (q v)) (hq u v))
    refine Finset.sum_le_sum (fun P _ => ?_)
    unfold anchor
    by_cases hu : cell u = P
    · have hv : cell v ≠ P := fun hv => huv (hu.trans hv.symm)
      rw [if_pos hu, if_neg hv, proj_of_mem K cellNodes hconn (x := q u) (by rw [← hu]; exact hcell u)]
      exact h9b P u _ hu (proj_isPort K cellNodes hconn hedge hv (hne P) (hcell v))
    · by_cases hv : cell v = P
      · rw [if_neg hu, if_pos hv, proj_of_mem K cellNodes hconn (x := q v) (by rw [← hv]; exact hcell v),
          WT.dist_comm,
          WT.dist_comm K]
        exact h9b P v _ hv (proj_isPort K cellNodes hconn hedge hu (hne P) (hcell u))
      · rw [if_neg hu, if_neg hv]
        exact h9c P _ _ (proj_isPort K cellNodes hconn hedge hu (hne P) (hcell u))
          (proj_isPort K cellNodes hconn hedge hv (hne P) (hcell v))

include hconn hedge hcellEdge hcell hleafK hleafT hq h9a h9b h9c in
lemma dualY_feasible [Fintype ι] (v₀ : Fin n) :
    IsDualFeasible d Finset.univ (dualY K q cellNodes cell t ev ep v₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold dualY
    refine Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun f hf => ?_))
    split_ifs
    · exact (t P).w_nonneg f (mem_edgeFinset.mp hf)
    · exact le_refl 0
  · intro A hA
    unfold dualY
    refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun f hf => ?_))
    rw [if_neg]
    rintro rfl
    apply hA
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · obtain ⟨c, hc, hrc⟩ := WT.exists_leaf_side (t P) (anchor K q cellNodes cell ev ep P v₀)
        (mem_edgeFinset.mp hf)
      obtain ⟨v, hv⟩ := leaf_anchor K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK
        hleafT P c hc
      exact ⟨v, by simp [sideCut, hv, hrc]⟩
    · intro h
      have : v₀ ∈ sideCut K q cellNodes cell t ev ep v₀ P f := h ▸ Finset.mem_univ v₀
      simp [sideCut] at this
  · intro u _ v _ _
    rw [sep_dualY]
    exact sum_anchor_le d K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hq h9a h9b h9c u v

end Hyp

theorem glue_le_cutLP (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (K : WeightedTree (Fin m)) (q : Fin n → Fin m) (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
    {ι : Type*} [Fintype ι] (cellNodes : ι → Finset (Fin m))
    (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (cell : Fin n → ι) (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (mm : ι → ℕ) (t : ∀ P, WeightedTree (Fin (mm P)))
    (ev : ∀ P, Fin n → Fin (mm P)) (ep : ∀ P, Fin m → Fin (mm P))
    (h9a : ∀ P u v, cell u = P → cell v = P → (t P).dist (ev P u) (ev P v) ≤ d u v)
    (h9b : ∀ P v p, cell v = P → IsPort cellNodes P p →
      (t P).dist (ev P v) (ep P p) ≤ K.dist (q v) p)
    (h9c : ∀ P p p', IsPort cellNodes P p → IsPort cellNodes P p' →
      (t P).dist (ep P p) (ep P p') ≤ K.dist p p')
    (hleafT : ∀ P c, (∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev P v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep P p = c)) :
    ∑ P, ∑ e ∈ (t P).G.edgeFinset, (t P).w e ≤ cutLP d Finset.univ := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨v₀⟩ := hn
    rw [← sum_dualY K q cellNodes cell t ev ep v₀]
    exact cutLP_weak_duality d hd _ _
      (dualY_feasible d K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK hleafT hq
        h9a h9b h9c v₀)
  ·
    have h0 : ∀ P, ∑ e ∈ (t P).G.edgeFinset, (t P).w e = 0 := by
      intro P
      refine Finset.sum_eq_zero (fun f hf => ?_)
      exfalso
      have : Nonempty (Fin (mm P)) := ⟨(Quot.out f).1⟩
      obtain ⟨c, hc, -⟩ := WT.exists_leaf_side (t P) (Classical.arbitrary _ : Fin (mm P))
        (mem_edgeFinset.mp hf)
      obtain ⟨v, -⟩ := leaf_anchor K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK
        hleafT P c hc
      exact hn ⟨v⟩
    simp only [h0, Finset.sum_const_zero]
    have := cutLP_weak_duality d hd Finset.univ (fun _ => 0)
      ⟨fun _ => le_refl 0, fun _ _ => rfl, fun u _ => absurd ⟨u⟩ hn⟩
    simpa using this

end MTSPGLE

end ASM12


section ASM13
-- from Solutions.RC.CoreCell

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSPGLE

section Pull
variable {X Y : Type*} (K : WeightedTree X) (f : Y ↪ X)
  (hc : (K.G.comap f).Connected)

noncomputable def pullTree : WeightedTree Y where
  G := K.G.comap f
  isTree := ⟨hc, IsAcyclic.of_comap f K.isTree.isAcyclic⟩
  w := fun e => K.w (Sym2.map f e)
  w_nonneg := fun e he => by
    induction e with
    | _ a b => exact K.w_nonneg _ (by simpa using he)

lemma pullTree_dist (a b : Y) : (pullTree K f hc).dist a b = K.dist (f a) (f b) := by
  let φ : K.G.comap f →g K.G := SimpleGraph.Hom.comap f K.G
  let W : (K.G.comap f).Walk a b := (pullTree K f hc).path a b
  have hW : (W.map φ).IsPath := Walk.IsPath.map (f := φ) f.injective (WT.path_isPath _ a b)
  have heq : W.map φ = K.path (f a) (f b) :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  have hmap : ∀ {u v : Y} (W : (K.G.comap f).Walk u v),
      KServer.walkWeight (fun x y => K.w s(x, y)) (W.map φ) =
        KServer.walkWeight (fun x y => K.w (Sym2.map f s(x, y))) W := by
    intro u v W
    unfold KServer.walkWeight
    rw [Walk.darts_map, List.map_map]
    rfl
  unfold WeightedTree.dist
  rw [← heq]
  exact (hmap W).symm

lemma pullTree_weight [Fintype X] [Fintype Y] :
    ∑ e ∈ (pullTree K f hc).G.edgeFinset, (pullTree K f hc).w e =
      ∑ g ∈ K.G.edgeFinset.filter (fun g => ∀ z ∈ g, z ∈ Set.range f), K.w g := by
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have himg : (pullTree K f hc).G.edgeFinset.image (Sym2.map f) =
      K.G.edgeFinset.filter (fun g => ∀ z ∈ g, z ∈ Set.range f) := by
    ext g
    induction g with
    | _ x y =>
      simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_filter]
      constructor
      · rintro ⟨e, he, hge⟩
        induction e with
        | _ a b =>
          rw [← hge, Sym2.map_mk]
          refine ⟨by simpa [pullTree] using he, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨a, rfl⟩
          · exact ⟨b, rfl⟩
      · rintro ⟨hxy, hr⟩
        obtain ⟨a, rfl⟩ := hr x (Sym2.mem_mk_left x y)
        obtain ⟨b, rfl⟩ := hr y (Sym2.mem_mk_right _ y)
        exact ⟨s(a, b), by simpa [pullTree] using hxy, rfl⟩
  rw [← himg, Finset.sum_image (fun e _ e' _ h => hinj h)]
  rfl

end Pull

section Cell
variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)

theorem coreCell_feasible (P : ι)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) (hne : (cellNodes P).Nonempty) :
    ∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep ∧
      (∀ u v, cell u = P → cell v = P → t.dist (ev u) (ev v) = K.dist (q u) (q v)) ∧
      (∀ v p, cell v = P → p ∈ cellNodes P → t.dist (ev v) (ep p) = K.dist (q v) p) ∧
      (∀ p p', p ∈ cellNodes P → p' ∈ cellNodes P → t.dist (ep p) (ep p') = K.dist p p') ∧
      ∑ e ∈ t.G.edgeFinset, t.w e = cellWeight K cellNodes P := by
  set s : Set (Fin m) := (cellNodes P : Set (Fin m)) with hs
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i = (e i : Fin m) := fun _ => rfl
  have hc : (K.G.comap f).Connected :=
    (Iso.comap e (K.G.induce s)).connected_iff.mpr ⟨hconn⟩
  let t := pullTree K f hc
  let r : Fin m → Fin (Fintype.card s) := fun x =>
    if h : x ∈ cellNodes P then e.symm ⟨x, h⟩ else e.symm ⟨x₀, hx₀⟩
  have hfr : ∀ x ∈ cellNodes P, f (r x) = x := by
    intro x hx
    simp only [r, dif_pos hx, hf, Equiv.apply_symm_apply]
  have hfS : ∀ i, f i ∈ cellNodes P := fun i => (e i).2
  have hrf : ∀ i, r (f i) = i := by
    intro i
    dsimp only [r]
    rw [dif_pos (hfS i)]
    exact e.symm_apply_apply i
  have hdist : ∀ x y, x ∈ cellNodes P → y ∈ cellNodes P → t.dist (r x) (r y) = K.dist x y := by
    intro x y hx hy
    rw [pullTree_dist, hfr x hx, hfr y hy]
  have hqP : ∀ v, cell v = P → q v ∈ cellNodes P := fun v hv => hv ▸ hcell v
  refine ⟨Fintype.card s, t, fun v => r (q v), r, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [hdist _ _ (hqP u hu) (hqP v hv)]
    exact hq u v
  · intro v p hv hp
    rw [hdist _ _ (hqP v hv) hp.1]
  · intro p p' hp hp'
    rw [hdist _ _ hp.1 hp'.1]
  · intro c hleaf
    by_cases hport : IsPort cellNodes P (f c)
    · exact Or.inr ⟨f c, hport, hrf c⟩
    · left
      have hnb : ∀ y, K.G.Adj (f c) y → y ∈ cellNodes P := by
        intro y hy
        obtain ⟨R, ⟨hcR, hyR⟩, -⟩ := hedge _ _ hy
        by_cases hRP : R = P
        · exact hRP ▸ hyR
        · exact absurd ⟨hfS c, R, hRP, hcR⟩ hport
      have hKleaf : ∀ y₁ y₂, K.G.Adj (f c) y₁ → K.G.Adj (f c) y₂ → y₁ = y₂ := by
        intro y₁ y₂ h₁ h₂
        have a₁ : t.G.Adj c (r y₁) := by
          show K.G.Adj (f c) (f (r y₁))
          rwa [hfr _ (hnb _ h₁)]
        have a₂ : t.G.Adj c (r y₂) := by
          show K.G.Adj (f c) (f (r y₂))
          rwa [hfr _ (hnb _ h₂)]
        have := hleaf _ _ a₁ a₂
        rw [← hfr _ (hnb _ h₁), ← hfr _ (hnb _ h₂), this]
      obtain ⟨s', hs'⟩ := hleafK _ hKleaf
      refine ⟨s', ?_, by simp only [hs', hrf]⟩
      by_contra hne'
      exact hport ⟨hfS c, cell s', hne', hs' ▸ hcell s'⟩
  · intro u v hu hv
    exact hdist _ _ (hqP u hu) (hqP v hv)
  · intro v p hv hp
    exact hdist _ _ (hqP v hv) hp
  · intro p p' hp hp'
    exact hdist _ _ hp hp'
  · rw [pullTree_weight, cellWeight]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_filter, Inside]
    refine and_congr_right (fun _ => forall₂_congr (fun z _ => ?_))
    constructor
    · rintro ⟨i, rfl⟩; exact hfS i
    · intro hz; exact ⟨r z, hfr z hz⟩

def IsInterval (P : ι) (p₁ p₂ : Fin m) : Prop :=
  cellNodes P = (K.path p₁ p₂).support.toFinset

theorem cellWeight_interval {P : ι} {p₁ p₂ : Fin m} (hI : IsInterval K cellNodes P p₁ p₂) :
    cellWeight K cellNodes P = K.dist p₁ p₂ := by
  rw [WT.dist_eq_sum, cellWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  rw [mem_edgeFinset] at hg
  suffices key : Inside cellNodes P g ↔ g ∈ (K.path p₁ p₂).edges by
    by_cases h : g ∈ (K.path p₁ p₂).edges
    · rw [if_pos h, if_pos (key.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (key.mp h'))]
  have hI' : cellNodes P = (K.path p₁ p₂).support.toFinset := hI
  simp only [Inside, hI', List.mem_toFinset]
  induction g with
  | _ x y =>
    constructor
    · intro hin
      by_contra hne
      have hx := hin x (Sym2.mem_mk_left x y)
      have hy := hin y (Sym2.mem_mk_right x y)
      have reach : ∀ z ∈ (K.path p₁ p₂).support, (K.G.deleteEdges {s(x, y)}).Reachable p₁ z := by
        intro z hz
        exact ⟨((K.path p₁ p₂).takeUntil z hz).toDeleteEdge s(x, y)
          (fun h => hne ((K.path p₁ p₂).edges_takeUntil_subset_edges hz h))⟩
      exact not_reach_of_adj K.isTree.isAcyclic hg ((reach x hx).symm.trans (reach y hy))
    · intro h z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact (K.path p₁ p₂).fst_mem_support_of_mem_edges h
      · exact (K.path p₁ p₂).snd_mem_support_of_mem_edges h

theorem interval_KP_ge (P : ι) (p₁ p₂ : Fin m) (hI : IsInterval K cellNodes P p₁ p₂)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) :
    (∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = K.dist p₁ p₂) ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      K.dist p₁ p₂ ≤ KP := by
  have hne : (cellNodes P).Nonempty := ⟨p₁, by rw [show cellNodes P = _ from hI, List.mem_toFinset]; exact Walk.start_mem_support _⟩
  obtain ⟨k, t, ev, ep, hF, -, -, -, hw⟩ :=
    coreCell_feasible d K q cellNodes cell P hconn hedge hcell hleafK hq hne
  rw [cellWeight_interval K cellNodes hI] at hw
  exact ⟨⟨k, t, ev, ep, hF, hw⟩, fun KP hKP => hw ▸ hKP k t ev ep hF⟩

end Cell

end MTSPRCE

end ASM13


section ASM14
-- from Solutions.RC.Undamaged

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPCC MTSPGLE

section Prefix
variable {N : ℕ}

def sp (N i : ℕ) : Finset (Fin (N + 1)) := Finset.univ.filter (fun z => z ≠ 0 ∧ z.val ≤ i)

noncomputable def ps (g : Fin (N + 1) → ℝ) (i : ℕ) : ℝ := ∑ z ∈ sp N i, g z

lemma ne_zero_iff (z : Fin (N + 1)) : z ≠ 0 ↔ z.val ≠ 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_zero]

lemma mem_sp {i : ℕ} {z : Fin (N + 1)} : z ∈ sp N i ↔ 0 < z.val ∧ z.val ≤ i := by
  simp only [sp, Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff]
  omega

lemma sp_zero : sp N 0 = ∅ := by
  ext z; simp only [mem_sp, Finset.notMem_empty, iff_false]; omega

lemma sp_mono {i j : ℕ} (h : i ≤ j) : sp N i ⊆ sp N j := by
  intro z hz; rw [mem_sp] at hz ⊢; omega

lemma sum_sp_sdiff (g : Fin (N + 1) → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ z ∈ sp N j \ sp N i, g z = ps g j - ps g i :=
  Finset.sum_sdiff_eq_sub (sp_mono h)

lemma sp_filter_le (i k : ℕ) : (sp N i).filter (fun z => z.val ≤ k) = sp N (min i k) := by
  ext z; simp only [Finset.mem_filter, mem_sp]; omega

lemma sp_sdiff_filter (i j k : ℕ) :
    (sp N j \ sp N i).filter (fun z => k < z.val) = sp N j \ sp N (max i k) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sp]; omega

lemma ps_nonneg (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) (i : ℕ) : 0 ≤ ps g i :=
  Finset.sum_nonneg (fun z _ => hg z)

lemma ps_mono (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) {i j : ℕ} (h : i ≤ j) : ps g i ≤ ps g j :=
  Finset.sum_le_sum_of_subset_of_nonneg (sp_mono h) (fun z _ _ => hg z)

lemma ps_le (g g' : Fin (N + 1) → ℝ) (h : ∀ z, g z ≤ g' z) (i : ℕ) : ps g i ≤ ps g' i :=
  Finset.sum_le_sum (fun z _ => h z)

lemma ps_sub_le (g g' : Fin (N + 1) → ℝ) (h : ∀ z, g z ≤ g' z) {i j : ℕ} (hij : i ≤ j) :
    ps g j - ps g i ≤ ps g' j - ps g' i := by
  rw [← sum_sp_sdiff g hij, ← sum_sp_sdiff g' hij]
  exact Finset.sum_le_sum (fun z _ => h z)

lemma sum_symmDiff_sp (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) (i j : ℕ) :
    ∑ z ∈ symmDiff (sp N i) (sp N j), g z = |ps g i - ps g j| := by
  rcases le_total i j with h | h
  · rw [symmDiff_of_le (sp_mono h), sum_sp_sdiff g h, abs_sub_comm,
      abs_of_nonneg (by linarith [ps_mono g hg h])]
  · rw [symmDiff_of_ge (sp_mono h), sum_sp_sdiff g h, abs_of_nonneg (by linarith [ps_mono g hg h])]

end Prefix

section Spine
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)

def foot (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)
    (x : Fin (N + 1)) : Fin (N + 1) :=
  if h : x.val ≤ L then x else foot par hpar L (par x)
termination_by x.val
decreasing_by exact hpar x (fun h0 => h (by rw [h0]; exact Nat.zero_le _))

noncomputable def hang (x : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (anc par hpar x).toFinset.filter (fun z => L < z.val)

noncomputable def depth (hw : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  ∑ z ∈ hang par hpar L x, hw z

lemma foot_of_le {x : Fin (N + 1)} (h : x.val ≤ L) : foot par hpar L x = x := by
  rw [foot, dif_pos h]

lemma foot_of_lt {x : Fin (N + 1)} (h : L < x.val) : foot par hpar L x = foot par hpar L (par x) := by
  rw [foot, dif_neg (by omega)]

lemma foot_le (x : Fin (N + 1)) : (foot par hpar L x).val ≤ L := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases h : x.val ≤ L
  · rw [foot_of_le par hpar L h]; exact h
  · have hx : x ≠ 0 := fun h0 => h (by rw [h0]; exact Nat.zero_le _)
    rw [foot_of_lt par hpar L (by omega)]
    exact ih _ (hpar x hx)

lemma hang_of_le {x : Fin (N + 1)} (h : x.val ≤ L) : hang par hpar L x = ∅ := by
  ext z
  simp only [hang, Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and,
    not_lt]
  intro hz
  have := (mem_anc par hpar hz).2
  rw [Fin.le_def] at this
  omega

variable (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

include hspine in

lemma anc_spine (x : Fin (N + 1)) :
    (anc par hpar x).toFinset.filter (fun z => ¬ L < z.val) = sp N (foot par hpar L x).val := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases hx : x = 0
  · subst hx
    rw [anc_zero, foot_of_le par hpar L (by simp), Fin.val_zero, sp_zero]
    rfl
  · rw [anc_of_ne par hpar hx, List.toFinset_cons, Finset.filter_insert, ih _ (hpar x hx)]
    by_cases hL : x.val ≤ L
    · have hp := hspine x hx hL
      rw [if_pos (by omega), foot_of_le par hpar L hL, foot_of_le par hpar L (by omega)]
      ext z
      simp only [Finset.mem_insert, mem_sp, Fin.ext_iff]
      have := (ne_zero_iff x).mp hx
      omega
    · rw [if_neg (by omega), foot_of_lt par hpar L (x := x) (by omega)]

variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)

lemma filter_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) (p : α → Prop) [DecidablePred p] :
    (symmDiff s t).filter p = symmDiff (s.filter p) (t.filter p) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto

include hspine in

theorem ptree_dist_split (x y : Fin (N + 1)) :
    (ptree par hpar c hc).dist x y =
      ∑ z ∈ symmDiff (hang par hpar L x) (hang par hpar L y), c z +
        ∑ z ∈ symmDiff (sp N (foot par hpar L x).val) (sp N (foot par hpar L y).val), c z := by
  rw [ptree_dist_symmDiff, ← Finset.sum_filter_add_sum_filter_not _ (fun z => L < z.val),
    filter_symmDiff, filter_symmDiff, anc_spine par hpar L hspine, anc_spine par hpar L hspine]
  rfl

end Spine

section Regular
variable {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)

noncomputable def regW (z : Fin (N + 1)) : ℝ :=
  if z.val ≤ L then (if z.val ≤ g₁ ∨ g₂ < z.val then 0 else b z) else hw z

variable {L b hw g₁ g₂}

lemma regW_nonneg (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (z : Fin (N + 1)) :
    0 ≤ regW L b hw g₁ g₂ z := by
  unfold regW; split_ifs <;> first | exact le_refl 0 | exact hb0 z | exact hw0 z

lemma regW_le (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) : regW L b hw g₁ g₂ z ≤ b z := by
  unfold regW; rw [if_pos hz]; split_ifs
  · exact hb0 z
  · exact le_refl _

lemma regW_hang {z : Fin (N + 1)} (hz : L < z.val) : regW L b hw g₁ g₂ z = hw z := by
  unfold regW; rw [if_neg (by omega)]

lemma regW_le_g₁ (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    regW L b hw g₁ g₂ z ≤ b z - (if z.val ≤ g₁ then b z else 0) := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma regW_le_g₂ (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    regW L b hw g₁ g₂ z ≤ b z - (if g₂ < z.val then b z else 0) := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma regW_ge (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    b z - (if z.val ≤ g₁ then b z else 0) - (if g₂ < z.val then b z else 0) ≤ regW L b hw g₁ g₂ z := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma ps_regW_le₁ (hb0 : ∀ z, 0 ≤ b z) (r : ℝ) (hund₁ : 3 * r ≤ ps b g₁) {f : ℕ} (hf : f ≤ L) :
    ps (regW L b hw g₁ g₂) f ≤ max 0 (ps b f - 3 * r) := by
  have h1 : ps (regW L b hw g₁ g₂) f ≤ ps b f - ps b (min f g₁) := by
    unfold ps
    refine le_trans (Finset.sum_le_sum (fun z hz => regW_le_g₁ hb0 (le_trans (mem_sp.mp hz).2 hf)))
      (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sp_filter_le]
  rcases le_total f g₁ with h | h
  · rw [min_eq_left h] at h1; exact le_trans h1 (by simp)
  · rw [min_eq_right h] at h1; exact le_trans h1 (by linarith [le_max_right 0 (ps b f - 3 * r)])

lemma ps_regW_le₂ (hb0 : ∀ z, 0 ≤ b z) (r : ℝ) (hg₂ : g₂ ≤ L) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    {f : ℕ} (hf : f ≤ L) :
    ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) f ≤ max 0 ((ps b L - ps b f) - 3 * r) := by
  have h1 : ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) f ≤
      (ps b L - ps b f) - (ps b L - ps b (max f g₂)) := by
    rw [← sum_sp_sdiff _ hf, ← sum_sp_sdiff _ hf, ← sum_sp_sdiff _ (max_le hf hg₂)]
    refine le_trans (Finset.sum_le_sum (fun z hz => regW_le_g₂ hb0
      (mem_sp.mp (Finset.mem_sdiff.mp hz).1).2)) (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sp_sdiff_filter]
  rcases le_total g₂ f with h | h
  · rw [max_eq_left h] at h1; exact le_trans h1 (by simp)
  · rw [max_eq_right h] at h1; exact le_trans h1 (by linarith [le_max_right 0 (ps b L - ps b f - 3 * r)])

variable (L b hw g₁ g₂) (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
  (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z)

noncomputable def regTree : WeightedTree (Fin (N + 1)) :=
  ptree par hpar (regW L b hw g₁ g₂) (regW_nonneg hb0 hw0)

variable (hL : L ≤ N) (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

def lnode {l k : ℕ} (h : l ≤ k) : Fin (k + 1) := ⟨l, Nat.lt_succ_of_le h⟩

include hspine in
lemma regTree_dist (x y : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x y =
      ∑ z ∈ symmDiff (hang par hpar L x) (hang par hpar L y), hw z +
        ∑ z ∈ symmDiff (sp N (foot par hpar L x).val) (sp N (foot par hpar L y).val),
          regW L b hw g₁ g₂ z := by
  rw [regTree, ptree_dist_split par hpar L hspine]
  congr 1
  refine Finset.sum_congr rfl (fun z hz => regW_hang ?_)
  rcases Finset.mem_symmDiff.mp hz with ⟨h, -⟩ | ⟨h, -⟩ <;> exact (Finset.mem_filter.mp h).2

include hspine in

lemma regTree_dist_p₁ (x : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x 0 =
      depth par hpar L hw x + ps (regW L b hw g₁ g₂) (foot par hpar L x).val := by
  rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine, hang_of_le par hpar L (x := 0) (by simp),
    foot_of_le par hpar L (x := 0) (by simp), Fin.val_zero, sp_zero, ← Finset.bot_eq_empty, symmDiff_bot,
    symmDiff_bot]
  rfl

include hspine in

lemma regTree_dist_p₂ (x : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x (lnode hL) =
      depth par hpar L hw x + (ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) (foot par hpar L x).val) := by
  have hl : (lnode hL : Fin (N + 1)).val ≤ L := le_refl L
  rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine, hang_of_le par hpar L hl,
    foot_of_le par hpar L hl, show ((lnode hL : Fin (N + 1)) : ℕ) = L from rfl,
    ← Finset.bot_eq_empty, symmDiff_bot, symmDiff_of_le (sp_mono (foot_le par hpar L x)),
    sum_sp_sdiff _ (foot_le par hpar L x)]
  rfl

include hspine in
lemma regTree_dist_ports :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (lnode hL) = ps (regW L b hw g₁ g₂) L := by
  rw [regTree_dist_p₂ L b hw g₁ g₂ par hpar hb0 hw0 hL hspine, depth, hang_of_le par hpar L (x := 0) (by simp),
    foot_of_le par hpar L (x := 0) (by simp), Fin.val_zero]
  simp [ps, sp_zero]

include hspine in

theorem regTree_h9 {n : ℕ} (d : Fin n → Fin n → ℝ) (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z)
    (r : ℝ) (hr : 0 ≤ r) (hg₂ : g₂ ≤ L)
    (hund₁ : 3 * r ≤ ps b g₁) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    (inP : Fin n → Prop) (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ L)
    (halign : ∀ v, inP v → |ps b (foot par hpar L (ev v)).val - ps b (pos v)| ≤ r)
    (hdepth : ∀ v, inP v → depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, inP v → (ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r) →
      depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, inP u → inP v →
      ∑ z ∈ symmDiff (hang par hpar L (ev u)) (hang par hpar L (ev v)), hw z +
        |ps b (foot par hpar L (ev u)).val - ps b (foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, inP v ∧ ev v = x) :
    let t := regTree L b hw g₁ g₂ par hpar hb0 hw0
    (∀ u v, inP u → inP v → t.dist (ev u) (ev v) ≤ d u v) ∧
    (∀ v, inP v → t.dist (ev v) 0 ≤ ps a (pos v)) ∧
    (∀ v, inP v → t.dist (ev v) (lnode hL) ≤ ps a L - ps a (pos v)) ∧
    t.dist 0 (lnode hL) ≤ ps a L ∧
    (∀ c, (∀ y₁ y₂, t.G.Adj c y₁ → t.G.Adj c y₂ → y₁ = y₂) →
      (∃ v, inP v ∧ ev v = c) ∨ c = 0 ∨ c = lnode hL) := by
  intro t
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hb0 z).trans (hba z)
  have hdep0 : ∀ x, 0 ≤ depth par hpar L hw x := fun x => Finset.sum_nonneg (fun z _ => hw0 z)
  refine ⟨fun u v hu hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_, fun c hc => ?_⟩
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev u) (ev v) ≤ d u v
    rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine]
    refine le_trans ?_ (hdom u v hu hv)
    rw [← sum_symmDiff_sp b hb0]
    refine add_le_add_right (Finset.sum_le_sum (fun z hz => regW_le hb0 ?_)) _
    rcases Finset.mem_symmDiff.mp hz with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (mem_sp.mp h).2 (foot_le par hpar L _)
    · exact le_trans (mem_sp.mp h).2 (foot_le par hpar L _)
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) 0 ≤ _
    rw [regTree_dist_p₁ L b hw g₁ g₂ par hpar hb0 hw0 hspine]
    have hf := foot_le par hpar L (ev v)
    have h1 := ps_regW_le₁ (hw := hw) (g₂ := g₂) hb0 r hund₁ hf
    have h2 := (abs_le.mp (halign v hv)).2
    have h3 := ps_le b a hba (pos v)
    have h4 := ps_nonneg a ha0 (pos v)
    by_cases hg : ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r
    · rw [hguard v hv hg, zero_add]
      refine le_trans h1 (max_le h4 (by linarith))
    · push Not at hg
      have h5 := hdepth v hv
      rcases le_total (ps b (foot par hpar L (ev v)).val - 3 * r) 0 with h | h
      · rw [max_eq_left h] at h1; linarith
      · rw [max_eq_right h] at h1; linarith
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) (lnode hL) ≤ _
    rw [regTree_dist_p₂ L b hw g₁ g₂ par hpar hb0 hw0 hL hspine]
    have hf := foot_le par hpar L (ev v)
    have h1 := ps_regW_le₂ (hw := hw) (g₁ := g₁) hb0 r hg₂ hund₂ hf
    have h2 := (abs_le.mp (halign v hv)).1
    have h3 := ps_sub_le b a hba (hpos v hv)
    have h4 : 0 ≤ ps a L - ps a (pos v) := by linarith [ps_mono a ha0 (hpos v hv)]
    by_cases hg : ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r
    · rw [hguard v hv hg, zero_add]
      refine le_trans h1 (max_le h4 (by linarith))
    · push Not at hg
      have h5 := hdepth v hv
      rcases le_total (ps b L - ps b (foot par hpar L (ev v)).val - 3 * r) 0 with h | h
      · rw [max_eq_left h] at h1; linarith
      · rw [max_eq_right h] at h1; linarith
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (lnode hL) ≤ _
    rw [regTree_dist_ports L b hw g₁ g₂ par hpar hb0 hw0 hL hspine]
    exact le_trans (Finset.sum_le_sum (fun z hz => regW_le hb0 (mem_sp.mp hz).2)) (ps_le b a hba L)
  ·
    by_cases h0 : c = 0
    · exact Or.inr (Or.inl h0)
    by_cases hcL : c.val = L
    · exact Or.inr (Or.inr (Fin.ext hcL))
    have hnochild := ptree_leaf par hpar _ (regW_nonneg hb0 hw0) h0 hc
    by_cases hlt : c.val < L
    · exfalso
      let z : Fin (N + 1) := ⟨c.val + 1, by omega⟩
      have hz0 : z ≠ 0 := by rw [ne_zero_iff]; simp [z]
      refine hnochild z hz0 (Fin.ext ?_)
      have hzv : z.val = c.val + 1 := rfl
      have := hspine z hz0 (by omega)
      omega
    · obtain ⟨v, hv, hev⟩ := hleafH c (by omega) hnochild
      exact Or.inl ⟨v, hv, hev⟩

lemma sp_filter_gt (j k : ℕ) : (sp N j).filter (fun z => k < z.val) = sp N j \ sp N k := by
  ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sp]; omega

theorem regTree_weight (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : ps a g₁ ≤ 6 * r) (hlen₂ : ps a L - ps a g₂ ≤ 6 * r) :
    ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset, (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e =
      ps (regW L b hw g₁ g₂) L + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ∧
    ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset, (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e := by
  have hsplit : ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
      (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e =
      ps (regW L b hw g₁ g₂) L + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z := by
    rw [regTree, ptree_weight, ← Finset.sum_filter_add_sum_filter_not _ (fun z => z.val ≤ L)]
    have e1 : (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).filter (fun z => z.val ≤ L) = sp N L := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sp, ne_zero_iff]; omega
    have e2 : (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).filter (fun z => ¬ z.val ≤ L) =
        Finset.univ.filter (fun z : Fin (N + 1) => L < z.val) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff]; omega
    rw [e1, e2]
    congr 1
    exact Finset.sum_congr rfl (fun z hz => regW_hang (Finset.mem_filter.mp hz).2)
  refine ⟨hsplit, ?_⟩
  rw [hsplit]
  have hcore : ps b L - ps b g₁ - (ps b L - ps b g₂) ≤ ps (regW L b hw g₁ g₂) L := by
    unfold ps
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun z hz => regW_ge hb0 (mem_sp.mp hz).2))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      sp_filter_le, min_eq_right hg₁, sp_filter_gt, sum_sp_sdiff _ hg₂]
    rfl
  have h1 := ps_le b a hba g₁
  have h2 := ps_sub_le b a hba hg₂
  linarith

include hspine in

theorem lemma_8_8 {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) (P : ι) (p₁ p₂ : Fin m)
    (hp₁ : IsPort cellNodes P p₁) (hp₂ : IsPort cellNodes P p₂) (hp₁₂ : p₁ ≠ p₂)
    (hports : ∀ p, IsPort cellNodes P p → p = p₁ ∨ p = p₂)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hr : 0 ≤ r) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : ps a g₁ ≤ 6 * r) (hlen₂ : ps a L - ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ ps b g₁) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hK₁ : ∀ v, cell v = P → K.dist (q v) p₁ = ps a (pos v))
    (hK₂ : ∀ v, cell v = P → K.dist (q v) p₂ = ps a L - ps a (pos v))
    (hK₁₂ : K.dist p₁ p₂ = ps a L)
    (hpos : ∀ v, cell v = P → pos v ≤ L)
    (halign : ∀ v, cell v = P → |ps b (foot par hpar L (ev v)).val - ps b (pos v)| ≤ r)
    (hdepth : ∀ v, cell v = P → depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, cell v = P → (ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r) →
      depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, cell u = P → cell v = P →
      ∑ z ∈ symmDiff (hang par hpar L (ev u)) (hang par hpar L (ev v)), hw z +
        |ps b (foot par hpar L (ev u)).val - ps b (foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, cell v = P ∧ ev v = x) :
    Feasible d K q cellNodes cell P (regTree L b hw g₁ g₂ par hpar hb0 hw0) ev
        (fun p => if p = p₁ then 0 else lnode hL) ∧
    ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
        (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤ KP := by
  obtain ⟨h9a, h9b₁, h9b₂, h9c, hleaf⟩ := regTree_h9 L b hw g₁ g₂ par hpar hb0 hw0 hL hspine d a hba r hr
    hg₂ hund₁ hund₂ (fun v => cell v = P) ev pos hpos halign hdepth hguard hdom hleafH
  have hW := (regTree_weight L b hw g₁ g₂ par hpar hb0 hw0 a hba r hg₁ hg₂ hlen₁ hlen₂).2
  set t := regTree L b hw g₁ g₂ par hpar hb0 hw0
  have hF : Feasible d K q cellNodes cell P t ev (fun p => if p = p₁ then 0 else lnode hL) := by
    refine ⟨fun u v hu hv => h9a u v hu hv, fun v p hv hp => ?_, fun p p' hp hp' => ?_, fun c hc => ?_⟩
    · dsimp only
      rcases hports p hp with rfl | rfl
      · rw [if_pos rfl, hK₁ v hv]; exact h9b₁ v hv
      · rw [if_neg (Ne.symm hp₁₂), hK₂ v hv]; exact h9b₂ v hv
    · dsimp only
      rcases hports p hp with rfl | rfl <;> rcases hports p' hp' with rfl | rfl
      · rw [if_pos rfl, WT.dist_self, WT.dist_self]
      · rw [if_pos rfl, if_neg (Ne.symm hp₁₂), hK₁₂]; exact h9c
      · rw [if_pos rfl, if_neg (Ne.symm hp₁₂), WT.dist_comm, WT.dist_comm K, hK₁₂]; exact h9c
      · rw [if_neg (Ne.symm hp₁₂), WT.dist_self, WT.dist_self]
    · dsimp only
      rcases hleaf c hc with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨p₁, hp₁, by rw [if_pos rfl]; exact h.symm⟩
      · exact Or.inr ⟨p₂, hp₂, by rw [if_neg (Ne.symm hp₁₂)]; exact h.symm⟩
  exact ⟨hF, hW, fun KP hKP => le_trans hW (hKP _ t ev _ hF)⟩

end Regular

end MTSPRCE

end ASM14


section ASM15
-- from Solutions.RC.IntervalPos

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPGLE

variable {m : ℕ} (K : WeightedTree (Fin m)) (p₁ p₂ : Fin m)

noncomputable def pathW : List ℝ :=
  (K.path p₁ p₂).darts.map (fun d => K.w s(d.toProd.1, d.toProd.2))

lemma length_pathW : (pathW K p₁ p₂).length = (K.path p₁ p₂).length := by
  simp [pathW]

lemma dist_getVert_left (i : ℕ) :
    K.dist p₁ ((K.path p₁ p₂).getVert i) = ((pathW K p₁ p₂).take i).sum := by
  have hW : ((K.path p₁ p₂).take i).IsPath := (WT.path_isPath K p₁ p₂).take i
  have heq : (K.path p₁ p₂).take i = K.path p₁ ((K.path p₁ p₂).getVert i) :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  unfold WeightedTree.dist KServer.walkWeight
  rw [← heq, Walk.darts_take, pathW, List.map_take]

lemma dist_getVert_right (i : ℕ) :
    K.dist ((K.path p₁ p₂).getVert i) p₂ = ((pathW K p₁ p₂).drop i).sum := by
  have hW : ((K.path p₁ p₂).drop i).IsPath := (WT.path_isPath K p₁ p₂).drop i
  have heq : (K.path p₁ p₂).drop i = K.path ((K.path p₁ p₂).getVert i) p₂ :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  unfold WeightedTree.dist KServer.walkWeight
  rw [← heq, Walk.darts_drop, pathW, List.map_drop]

noncomputable def pathA (N : ℕ) (z : Fin (N + 1)) : ℝ :=
  if h : 0 < z.val ∧ z.val ≤ (pathW K p₁ p₂).length then (pathW K p₁ p₂)[z.val - 1] else 0

lemma pathA_nonneg (N : ℕ) (z : Fin (N + 1)) : 0 ≤ pathA K p₁ p₂ N z := by
  unfold pathA
  split_ifs with h
  · simp only [pathW, List.getElem_map]
    exact K.w_nonneg _ (Dart.edge_mem _)
  · exact le_refl 0

lemma ps_pathA {N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) :
    ∀ i, i ≤ (K.path p₁ p₂).length → ps (pathA K p₁ p₂ N) i = ((pathW K p₁ p₂).take i).sum := by
  intro i
  induction i with
  | zero => intro _; simp [ps, sp_zero]
  | succ i ih =>
    intro hi
    have hl := length_pathW K p₁ p₂
    let z : Fin (N + 1) := ⟨i + 1, by omega⟩
    have hsp : sp N (i + 1) = insert z (sp N i) := by
      ext y; simp only [Finset.mem_insert, mem_sp, Fin.ext_iff, z]; omega
    have hz : z ∉ sp N i := by simp [mem_sp, z]
    have hlt : i < (pathW K p₁ p₂).length := by omega
    rw [ps, hsp, Finset.sum_insert hz, ← ps, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append, List.sum_singleton, add_comm]
    congr 1
    simp only [pathA, z]
    rw [dif_pos (by omega)]
    rfl

theorem interval_dists {N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) :
    (∀ i, i ≤ (K.path p₁ p₂).length →
      K.dist ((K.path p₁ p₂).getVert i) p₁ = ps (pathA K p₁ p₂ N) i) ∧
    (∀ i, i ≤ (K.path p₁ p₂).length →
      K.dist ((K.path p₁ p₂).getVert i) p₂ =
        ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length - ps (pathA K p₁ p₂ N) i) ∧
    K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
  have hl := length_pathW K p₁ p₂
  have hall : K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
    rw [ps_pathA K p₁ p₂ hN _ le_rfl, ← hl, List.take_length]
    unfold WeightedTree.dist KServer.walkWeight
    rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, hall⟩
  · rw [WT.dist_comm, dist_getVert_left, ps_pathA K p₁ p₂ hN i hi]
  · rw [dist_getVert_right, ← hall, ps_pathA K p₁ p₂ hN i hi]
    have := List.sum_take_add_sum_drop (pathW K p₁ p₂) i
    have h2 : K.dist p₁ p₂ = (pathW K p₁ p₂).sum := by
      unfold WeightedTree.dist KServer.walkWeight; rfl
    linarith

lemma exists_pos {x : Fin m} (hx : x ∈ (K.path p₁ p₂).support) :
    ∃ i, i ≤ (K.path p₁ p₂).length ∧ (K.path p₁ p₂).getVert i = x := by
  obtain ⟨i, h1, h2⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨i, h2, h1⟩

theorem interval_hK {n N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) (q : Fin n → Fin m) (inP : Fin n → Prop)
    (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ (K.path p₁ p₂).length ∧ (K.path p₁ p₂).getVert (pos v) = q v) :
    (∀ v, inP v → K.dist (q v) p₁ = ps (pathA K p₁ p₂ N) (pos v)) ∧
    (∀ v, inP v → K.dist (q v) p₂ =
      ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length - ps (pathA K p₁ p₂ N) (pos v)) ∧
    K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
  obtain ⟨h1, h2, h3⟩ := interval_dists K p₁ p₂ hN
  refine ⟨fun v hv => ?_, fun v hv => ?_, h3⟩
  · rw [← (hpos v hv).2]; exact h1 _ (hpos v hv).1
  · rw [← (hpos v hv).2]; exact h2 _ (hpos v hv).1

end MTSPRCE

end ASM15


section ASM16
-- from Solutions.AL.Tree

open scoped Classical

namespace MTSPAL
open SimpleGraph
section TreeLem
variable {V : Type*} {G : SimpleGraph V}

lemma mem_path_edges_iff (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (e : Sym2 V) : e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable u v := by
  classical
  constructor
  · intro he hR
    obtain ⟨q⟩ := hR
    let q' := q.toPath
    have hq'p : (q'.val.mapLe (G.deleteEdges_le {e})).IsPath := q'.property.mapLe _
    have heq : q'.val.mapLe (G.deleteEdges_le {e}) = p := by
      have := (hT.existsUnique_path u v).unique hq'p hp
      exact this
    rw [← heq, Walk.edges_mapLe_eq_edges] at he
    have := q'.val.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  · intro hR
    by_contra he
    exact hR ⟨p.toDeleteEdge e he⟩

end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)

lemma path_isPath (a b : X) : (T.path a b).IsPath :=
  (T.isTree.existsUnique_path a b).exists.choose_spec

lemma mem_path_edges (a b : X) (e : Sym2 X) :
    e ∈ (T.path a b).edges ↔ ¬ (T.G.deleteEdges {e}).Reachable a b :=
  mem_path_edges_iff T.isTree _ (path_isPath T a b) e

lemma dist_eq_sum [Fintype X] (a b : X) :
    T.dist a b = ∑ e ∈ T.G.edgeFinset, if e ∈ (T.path a b).edges then T.w e else 0 := by
  have hp := path_isPath T a b
  have h1 : T.dist a b = ((T.path a b).edges.map T.w).sum := by
    unfold TreeCoverLB.WeightedTree.dist KServer.walkWeight
    rw [Walk.edges, List.map_map]
    rfl
  rw [h1, ← List.sum_toFinset _ hp.isTrail.edges_nodup, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [List.mem_toFinset, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h => ⟨(T.path a b).edges_subset_edgeSet h, h⟩, fun h => h.2⟩

lemma dist_comm [Fintype X] (a b : X) : T.dist a b = T.dist b a := by
  rw [dist_eq_sum, dist_eq_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mem_path_edges, reachable_comm]

end WT

end MTSPAL

end ASM16


section ASM17
-- from Solutions.AL.Paths

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

section KSide
variable {m : ℕ}

noncomputable def Pk (K : WeightedTree (Fin m)) (x y : Fin m) : Finset (Sym2 (Fin m)) :=
  K.G.edgeFinset.filter (fun f => ¬ (K.G.deleteEdges {f}).Reachable x y)

variable (K : WeightedTree (Fin m))

lemma mem_Pk {x y : Fin m} {f : Sym2 (Fin m)} :
    f ∈ Pk K x y ↔ f ∈ K.G.edgeSet ∧ ¬ (K.G.deleteEdges {f}).Reachable x y := by
  rw [Pk, Finset.mem_filter, mem_edgeFinset]

lemma Pk_subset (x y : Fin m) : Pk K x y ⊆ K.G.edgeFinset := Finset.filter_subset _ _

lemma dist_eq_Pk (x y : Fin m) : K.dist x y = ∑ f ∈ Pk K x y, K.w f := by
  rw [WT.dist_eq_sum, Pk, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases h : f ∈ (K.path x y).edges
  · rw [if_pos h, if_pos ((WT.mem_path_edges K x y f).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((WT.mem_path_edges K x y f).mpr h'))]

end KSide

end MTSPAL

end ASM17


section ASM20
-- from Solutions.AL.CoreAlignment

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

def reweight {X : Type*} (K : WeightedTree X) (w' : Sym2 X → ℝ) (h : ∀ e ∈ K.G.edgeSet, 0 ≤ w' e) :
    WeightedTree X :=
  { G := K.G, isTree := K.isTree, w := w', w_nonneg := h }

end MTSPAL

end ASM20


section ASM21
-- from Solutions.PM.PortForest

open scoped Classical

namespace MTSPPME
open SimpleGraph TreeCoverLB MTSPGLE

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)

lemma mP_le {P : ι} {F : SimpleGraph (Fin n ⊕ Fin m)} (hF : IsPortRootedForest cellNodes cell P F) :
    mP d K q cellNodes cell P ≤ pfWeight d K q F :=
  ciInf_le (Set.finite_range _).bddBelow (⟨F, hF⟩ : {F // IsPortRootedForest cellNodes cell P F})

lemma dist_nonneg (a b : Fin m) : 0 ≤ K.dist a b := by
  rw [WT.dist_eq_sum]
  refine Finset.sum_nonneg (fun e he => ?_)
  split_ifs
  · exact K.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl 0

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)

include hq in
lemma dist_le_edgeCost (a x : Fin n) : K.dist (q a) (q x) ≤ DoublingMST.edgeCost d s(a, x) :=
  le_min (hq a x) (by rw [WT.dist_comm]; exact hq x a)

include hq in
lemma edgeCost_nonneg (e : Sym2 (Fin n)) : 0 ≤ DoublingMST.edgeCost d e := by
  induction e with
  | _ a b => exact (dist_nonneg K _ _).trans (dist_le_edgeCost d K q hq a b)

include hq in
lemma pfCost_nonneg (e : Sym2 (Fin n ⊕ Fin m)) : 0 ≤ pfCost d K q e := by
  induction e with
  | _ x y =>
    show 0 ≤ cst d K q x y
    cases x <;> cases y
    · exact edgeCost_nonneg d K q hq _
    · exact dist_nonneg K _ _
    · exact dist_nonneg K _ _
    · exact le_refl 0

include hconn in

lemma dist_proj_le {P : ι} {a x : Fin n} (ha : q a ∈ cellNodes P) :
    K.dist (q a) (proj K cellNodes P (q x)) ≤ K.dist (q a) (q x) := by
  have hP : (cellNodes P).Nonempty := ⟨_, ha⟩
  conv_lhs => rw [← proj_of_mem K cellNodes hconn ha]
  rw [WT.dist_eq_sum, WT.dist_eq_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (path_proj K cellNodes hconn hP _ _ h1).2 h2
  · exact K.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl _

include hconn hedge hcell hq in

theorem mP_le_touch {E : Finset (Sym2 (Fin n))} (hE : (DoublingMST.completeGraph n).SpanConnected E)
    {P : ι} (hP : ∃ v, cell v ≠ P) :
    mP d K q cellNodes cell P ≤
      ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e := by

  set I := E.filter (fun e => ∀ z ∈ e, cell z = P) with hI
  set GI : SimpleGraph (Fin n) := fromEdgeSet (I : Set (Sym2 (Fin n))) with hGI
  set comp : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (GI.Reachable u) with hcomp
  have mem_comp : ∀ u w, w ∈ comp u ↔ GI.Reachable u w := by simp [hcomp]
  have comp_eq : ∀ u w, GI.Reachable u w → comp u = comp w := by
    intro u w h
    ext z
    rw [mem_comp, mem_comp]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have adjI : ∀ u w, s(u, w) ∈ I → GI.Reachable u w := by
    intro u w h
    by_cases huw : u = w
    · subst huw; exact Reachable.refl _
    · exact Adj.reachable (by rw [hGI, fromEdgeSet_adj]; exact ⟨h, huw⟩)

  have hout : ∀ u, cell u = P → ∃ a x, GI.Reachable u a ∧ cell a = P ∧ cell x ≠ P ∧ s(a, x) ∈ E := by
    intro u hu
    obtain ⟨v, hv⟩ := hP
    obtain ⟨W, hW⟩ := hE u v
    suffices key : ∀ a₀ b (W : (DoublingMST.completeGraph n).Walk a₀ b), (∀ e ∈ W.edges, e ∈ E) →
        cell b ≠ P → GI.Reachable u a₀ → cell a₀ = P →
        ∃ a x, GI.Reachable u a ∧ cell a = P ∧ cell x ≠ P ∧ s(a, x) ∈ E from
      key u v W hW hv (Reachable.refl _) hu
    intro a₀ b W
    induction W with
    | nil v => intro _ hb _ ha; exact absurd ha hb
    | @cons a₀ c b e h W ih =>
      intro hW hb hr ha
      have heE : e ∈ E := hW e (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
      have he : e = s(a₀, c) := h
      subst he
      by_cases hc : cell c = P
      · refine ih (fun e' he' => hW e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he'])) hb
          (hr.trans (adjI _ _ ?_)) hc
        rw [hI, Finset.mem_filter]
        refine ⟨heE, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · exact ⟨a₀, c, hr, ha, hc, heE⟩

  obtain ⟨v₀, -⟩ := hP
  have hout' : ∀ S : Finset (Fin n), ∃ ax : Fin n × Fin n, (∃ u, cell u = P ∧ comp u = S) →
      ax.1 ∈ S ∧ cell ax.1 = P ∧ cell ax.2 ≠ P ∧ s(ax.1, ax.2) ∈ E := by
    intro S
    by_cases hS : ∃ u, cell u = P ∧ comp u = S
    · obtain ⟨u, hu, rfl⟩ := hS
      obtain ⟨a, x, hr, ha, hx, hax⟩ := hout u hu
      exact ⟨(a, x), fun _ => ⟨(mem_comp u a).mpr hr, ha, hx, hax⟩⟩
    · exact ⟨(v₀, v₀), fun h => absurd h hS⟩
  choose ax hax using hout'
  set VP := Finset.univ.filter (fun u => cell u = P) with hVP
  set Comps := VP.image comp with hComps
  have hComp : ∀ S ∈ Comps, ∃ u, cell u = P ∧ comp u = S := by
    intro S hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩
  have hcomp_a : ∀ S ∈ Comps, comp (ax S).1 = S := by
    intro S hS
    obtain ⟨u, hu, rfl⟩ := hComp S hS
    exact (comp_eq _ _ ((mem_comp _ _).mp (hax _ ⟨u, hu, rfl⟩).1)).symm
  have hnonempty : ∀ S ∈ Comps, (cellNodes P).Nonempty := by
    intro S hS
    exact ⟨q (ax S).1, (hax S (hComp S hS)).2.1 ▸ hcell _⟩
  set pt : Finset (Fin n) → Fin m := fun S => proj K cellNodes P (q (ax S).2) with hpt
  have hpt_port : ∀ S ∈ Comps, IsPort cellNodes P (pt S) := fun S hS =>
    proj_isPort K cellNodes hconn hedge (hax S (hComp S hS)).2.2.1 (hnonempty S hS) (hcell _)
  set att : Finset (Fin n) → Sym2 (Fin n ⊕ Fin m) := fun S => s(.inl (ax S).1, .inr (pt S)) with hatt

  set H : Finset (Sym2 (Fin n ⊕ Fin m)) := I.image (Sym2.map Sum.inl) ∪ Comps.image att with hH
  set GH : SimpleGraph (Fin n ⊕ Fin m) := fromEdgeSet (H : Set (Sym2 (Fin n ⊕ Fin m))) with hGH
  have hIadj : ∀ u w, GI.Adj u w → GH.Adj (.inl u) (.inl w) := by
    intro u w huw
    rw [hGI, fromEdgeSet_adj] at huw
    rw [hGH, fromEdgeSet_adj]
    refine ⟨?_, fun h => huw.2 (Sum.inl_injective h)⟩
    rw [Finset.mem_coe, hH]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(u, w), huw.1, rfl⟩)
  have hIreach : ∀ u w, GI.Reachable u w → GH.Reachable (.inl u) (.inl w) := by
    intro u w h
    exact h.map (⟨Sum.inl, fun h => hIadj _ _ h⟩ : GI →g GH)

  let φ : Fin n ⊕ Fin m → Fin m := fun z => match z with
    | .inl v => pt (comp v)
    | .inr p => p
  have hφadj : ∀ x y, GH.Adj x y → φ x = φ y := by
    intro x y hxy
    rw [hGH, fromEdgeSet_adj, Finset.mem_coe, hH, Finset.mem_union] at hxy
    rcases hxy.1 with h | h
    · obtain ⟨e, heI, he⟩ := Finset.mem_image.mp h
      induction e with
      | _ u w =>
        rw [Sym2.map_mk, Sym2.eq_iff] at he
        have hr := comp_eq u w (adjI u w heI)
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · show pt (comp u) = pt (comp w); rw [hr]
        · show pt (comp w) = pt (comp u); rw [hr]
    · obtain ⟨S, hS, he⟩ := Finset.mem_image.mp h
      rw [hatt, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show pt (comp (ax S).1) = pt S; rw [hcomp_a S hS]
      · show pt S = pt (comp (ax S).1); rw [hcomp_a S hS]
  have hφreach : ∀ x y, GH.Reachable x y → φ x = φ y := by
    intro x y ⟨W⟩
    induction W with
    | nil => rfl
    | cons h _ ih => exact (hφadj _ _ h).trans ih

  obtain ⟨F, hFle, hFac, hFr⟩ := GH.exists_isAcyclic_reachable_eq_le
  have hFr' : ∀ x y, F.Reachable x y ↔ GH.Reachable x y := fun x y => by rw [hFr]
  have hF : IsPortRootedForest cellNodes cell P F := by
    refine ⟨hFac, ?_, ?_⟩
    · intro x y hxy
      have hxy' := hFle hxy
      rw [hGH, fromEdgeSet_adj, Finset.mem_coe, hH, Finset.mem_union] at hxy'
      rcases hxy'.1 with h | h
      · obtain ⟨e, heI, he⟩ := Finset.mem_image.mp h
        induction e with
        | _ u w =>
          rw [Sym2.map_mk, Sym2.eq_iff] at he
          rw [hI, Finset.mem_filter] at heI
          have hu := heI.2 u (Sym2.mem_mk_left u w)
          have hw := heI.2 w (Sym2.mem_mk_right u w)
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu, hw⟩
          · exact ⟨hw, hu⟩
      · obtain ⟨S, hS, he⟩ := Finset.mem_image.mp h
        rw [hatt, Sym2.eq_iff] at he
        have ha := (hax S (hComp S hS)).2.1
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hpt_port S hS⟩
        · exact ⟨ha, hpt_port S hS⟩
    · intro z hz
      refine ⟨φ z, ?_, fun p hp => (hφreach _ _ ((hFr' _ _).mp hp.2)).symm⟩
      cases z with
      | inr p => exact ⟨hz, Reachable.refl _⟩
      | inl v =>
        have hv : cell v = P := hz
        have hS : comp v ∈ Comps := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        refine ⟨hpt_port _ hS, (hFr' _ _).mpr ?_⟩
        refine (hIreach _ _ ((mem_comp _ _).mp (hax _ (hComp _ hS)).1)).trans (Adj.reachable ?_)
        rw [hGH, fromEdgeSet_adj]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS), Sum.inl_ne_inr⟩

  have hc := pfCost_nonneg d K q hq
  have hc' := edgeCost_nonneg d K q hq
  refine (mP_le d K q cellNodes cell hF).trans ?_
  have h1 : pfWeight d K q F ≤ ∑ e ∈ H, pfCost d K q e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc e)
    have := edgeSet_mono hFle (mem_edgeFinset.mp he)
    rw [hGH, edgeSet_fromEdgeSet] at this
    exact this.1
  have h2 : ∑ e ∈ H, pfCost d K q e ≤
      ∑ e ∈ I.image (Sym2.map Sum.inl), pfCost d K q e + ∑ e ∈ Comps.image att, pfCost d K q e := by
    have := Finset.sum_union_inter (s₁ := I.image (Sym2.map Sum.inl)) (s₂ := Comps.image att)
      (f := pfCost d K q)
    have h0 := Finset.sum_nonneg (fun e (_ : e ∈ I.image (Sym2.map Sum.inl) ∩ Comps.image att) => hc e)
    rw [hH]
    linarith
  have h3 : ∑ e ∈ I.image (Sym2.map Sum.inl), pfCost d K q e ≤ ∑ e ∈ I, DoublingMST.edgeCost d e := by
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hc _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun e _ => ?_)
    induction e with
    | _ u w => rfl
  set B := E.filter (fun e => (∃ z ∈ e, cell z = P) ∧ ¬ ∀ z ∈ e, cell z = P) with hB
  set out : Finset (Fin n) → Sym2 (Fin n) := fun S => s((ax S).1, (ax S).2) with hout_def
  have h4 : ∑ e ∈ Comps.image att, pfCost d K q e ≤ ∑ e ∈ B, DoublingMST.edgeCost d e := by
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hc _)).trans ?_
    have hinj : Set.InjOn out Comps := by
      intro S hS T hT hST
      have hSa := hax S (hComp S hS)
      have hTa := hax T (hComp T hT)
      rcases Sym2.eq_iff.mp hST with ⟨h, -⟩ | ⟨h, -⟩
      · rw [← hcomp_a S hS, ← hcomp_a T hT, h]
      · exact absurd (h ▸ hSa.2.1) hTa.2.2.1
    calc ∑ S ∈ Comps, pfCost d K q (att S)
        ≤ ∑ S ∈ Comps, DoublingMST.edgeCost d (out S) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          have hSa := hax S (hComp S hS)
          show K.dist (q (ax S).1) (proj K cellNodes P (q (ax S).2)) ≤ _
          exact (dist_proj_le K q cellNodes hconn (hSa.2.1 ▸ hcell _)).trans
            (dist_le_edgeCost d K q hq _ _)
      _ = ∑ e ∈ Comps.image out, DoublingMST.edgeCost d e := (Finset.sum_image hinj).symm
      _ ≤ ∑ e ∈ B, DoublingMST.edgeCost d e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc' e)
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
          have hSa := hax S (hComp S hS)
          rw [hB, Finset.mem_filter]
          exact ⟨hSa.2.2.2, ⟨_, Sym2.mem_mk_left _ _, hSa.2.1⟩,
            fun h => hSa.2.2.1 (h _ (Sym2.mem_mk_right _ _))⟩
  have h5 : ∑ e ∈ I, DoublingMST.edgeCost d e + ∑ e ∈ B, DoublingMST.edgeCost d e ≤
      ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e := by
    rw [← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc' e)
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp he with h | h
      · rw [hI, Finset.mem_filter] at h
        exact ⟨h.1, ⟨_, Sym2.out_fst_mem e, h.2 _ (Sym2.out_fst_mem e)⟩⟩
      · rw [hB, Finset.mem_filter] at h
        exact ⟨h.1, h.2.1⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      rw [hI, Finset.mem_filter] at h1
      rw [hB, Finset.mem_filter] at h2
      exact h2.2.2 h1.2
  linarith

include hconn hedge hcell hq in

theorem sum_mP_le_two_mul {E : Finset (Sym2 (Fin n))}
    (hE : (DoublingMST.completeGraph n).SpanConnected E) (𝒮 : Finset ι)
    (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, mP d K q cellNodes cell P ≤ 2 * ∑ e ∈ E, DoublingMST.edgeCost d e := by
  have hc' := edgeCost_nonneg d K q hq
  calc ∑ P ∈ 𝒮, mP d K q cellNodes cell P
      ≤ ∑ P ∈ 𝒮, ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e :=
        Finset.sum_le_sum (fun P hP =>
          mP_le_touch d K q cellNodes cell hconn hedge hcell hq hE (h𝒮 P hP))
    _ = ∑ e ∈ E, ∑ P ∈ 𝒮, if ∃ z ∈ e, cell z = P then DoublingMST.edgeCost d e else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ e ∈ E, 2 * DoublingMST.edgeCost d e := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hc' e)
        induction e with
        | _ a b =>
          have hsub : 𝒮.filter (fun P => ∃ z ∈ s(a, b), cell z = P) ⊆ {cell a, cell b} := by
            intro P hP
            obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.mp hP).2
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * ∑ e ∈ E, DoublingMST.edgeCost d e := (Finset.mul_sum _ _ _).symm

include hconn hedge hcell hq in

theorem sum_mP_le_two_mul_MST {E : Finset (Sym2 (Fin n))} (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (𝒮 : Finset ι) (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, mP d K q cellNodes cell P ≤ 2 * DoublingMST.treeWeight d E :=
  sum_mP_le_two_mul d K q cellNodes cell hconn hedge hcell hq hE.1.1 𝒮 h𝒮

end Hyp

end MTSPPME

end ASM21


section ASM23
-- from Solutions.FR.Fragments

namespace MTSPFRE

open Finset

noncomputable section
open Classical

variable {n : ℕ}

def sub (par : Fin n → Fin n) (v : Fin n) : Finset (Fin n) := univ.filter (fun u => Anc par u v)

def top (par : Fin n → Fin n) (F : Finset (Fin n)) (u : Fin n) : Fin n :=
  if h : ∃ j, par (par^[j] u) ∈ F then par^[Nat.find h] u else u

lemma anc_par (par : Fin n → Fin n) (u : Fin n) : Anc par u (par u) := ⟨1, rfl⟩

lemma anc_trans {par : Fin n → Fin n} {a b c : Fin n} (h1 : Anc par a b) (h2 : Anc par b c) :
    Anc par a c := by
  obtain ⟨i, rfl⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  exact ⟨j + i, Function.iterate_add_apply _ _ _ _⟩

section Forest

variable (par : Fin n → Fin n) (rank : Fin n → ℕ) (R : Finset (Fin n))
  (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v)
include hR

lemma Fsplit_up (S : Finset (Fin n)) {w x : Fin n} (hw : w ∈ Fsplit par R S)
    (hwx : Anc par w x) : x ∈ Fsplit par R S := by
  unfold Fsplit at hw ⊢
  rcases mem_union.1 hw with h | h
  · obtain ⟨k, rfl⟩ := hwx
    rw [Function.iterate_fixed (hR w h)]
    exact mem_union_left _ h
  · obtain ⟨y, hy, hyw⟩ := (mem_filter.1 h).2
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, hy, anc_trans hyw hwx⟩)

omit hR in
include hrank in
lemma reach_root : ∀ u, ∃ k, par^[k] u ∈ R := by
  intro u
  induction h : rank u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    by_cases hu : u ∈ R
    · exact ⟨0, hu⟩
    · obtain ⟨k, hk⟩ := ih (rank (par u)) (h ▸ hrank u hu) (par u) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

include hrank in
lemma top_exists (S : Finset (Fin n)) (u : Fin n) :
    ∃ j, par (par^[j] u) ∈ Fsplit par R S := by
  obtain ⟨k, hk⟩ := reach_root par rank R hrank u
  exact ⟨k, by rw [hR _ hk]; exact mem_union_left _ hk⟩

include hrank in
lemma top_spec (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ Fsplit par R S) :
    Anc par u (top par (Fsplit par R S) u) ∧ top par (Fsplit par R S) u ∉ Fsplit par R S ∧
      par (top par (Fsplit par R S) u) ∈ Fsplit par R S := by
  have hex := top_exists par rank R hR hrank S u
  have ht : top par (Fsplit par R S) u = par^[Nat.find hex] u := by
    unfold top; rw [dif_pos hex]
  rw [ht]
  refine ⟨⟨_, rfl⟩, ?_, Nat.find_spec hex⟩
  rcases hm : Nat.find hex with _ | i
  · simpa using hu
  · have := Nat.find_min hex (show i < Nat.find hex by omega)
    rwa [Function.iterate_succ_apply']

lemma exit_unique (S : Finset (Fin n)) {u x y : Fin n} (hx : Anc par u x) (hy : Anc par u y)
    (hxF : x ∉ Fsplit par R S) (hyF : y ∉ Fsplit par R S)
    (hpx : par x ∈ Fsplit par R S) (hpy : par y ∈ Fsplit par R S) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rcases lt_trichotomy i j with h | h | h
  · exfalso; apply hyF
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine Fsplit_up par R hR S hpx ⟨d, ?_⟩
    rw [← Function.iterate_succ_apply' par i, ← Function.iterate_add_apply]
    congr 1; omega
  · rw [h]
  · exfalso; apply hxF
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine Fsplit_up par R hR S hpy ⟨d, ?_⟩
    rw [← Function.iterate_succ_apply' par j, ← Function.iterate_add_apply]
    congr 1; omega

include hrank in

lemma top_unique (S : Finset (Fin n)) {u x : Fin n} (hu : u ∉ Fsplit par R S)
    (hx : Anc par u x) (hxF : x ∉ Fsplit par R S) (hpx : par x ∈ Fsplit par R S) :
    x = top par (Fsplit par R S) u := by
  obtain ⟨h1, h2, h3⟩ := top_spec par rank R hR hrank S u hu
  exact exit_unique par R hR S hx h1 hxF h2 hpx h3

include hrank in

lemma no_sample_in_sub_top (S : Finset (Fin n)) {u : Fin n} (hu : u ∉ Fsplit par R S) :
    ∀ x ∈ S, x ∉ sub par (top par (Fsplit par R S) u) := by
  intro x hxS hx
  apply (top_spec par rank R hR hrank S u hu).2.1
  exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, x, hxS, (mem_filter.1 hx).2⟩)

lemma eqv_of_anc (S : Finset (Fin n)) :
    ∀ (k : ℕ) (w : Fin n), par^[k] w ∉ Fsplit par R S →
      Relation.EqvGen (FragRel par (Fsplit par R S)) w (par^[k] w) := by
  intro k
  induction k with
  | zero => intro w _; exact Relation.EqvGen.refl _
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply] at hw ⊢
    have hpw : par w ∉ Fsplit par R S := fun h => hw (Fsplit_up par R hR S h ⟨k, rfl⟩)
    have hw0 : w ∉ Fsplit par R S := fun h => hpw (Fsplit_up par R hR S h (anc_par par w))
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hw0, hpw, rfl⟩) (ih _ hw)

include hrank in

theorem frag_eq_sub_top (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ Fsplit par R S) :
    frag par (Fsplit par R S) u = sub par (top par (Fsplit par R S) u) := by
  set F := Fsplit par R S with hF
  ext w
  simp only [frag, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (FragRel par F) a b →
        a = b ∨ (a ∉ F ∧ b ∉ F ∧ top par F a = top par F b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨ha, hb, rfl⟩ := hab
        right
        refine ⟨ha, hb, ?_⟩
        obtain ⟨h1, h2, h3⟩ := top_spec par rank R hR hrank S (par a) hb
        exact (top_unique par rank R hR hrank S ha (anc_trans (anc_par par a) h1) h2 h3).symm
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with h | ⟨h1, h2, h3⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨h2, h1, h3.symm⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2, h3⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨h4, h5, h6⟩
          · exact Or.inr ⟨h1, h2, h3⟩
          · exact Or.inr ⟨h1, h5, h3.trans h6⟩
    rcases key u w h with rfl | ⟨_, hw, ht⟩
    · exact mem_filter.2 ⟨mem_univ _, (top_spec par rank R hR hrank S _ hu).1⟩
    · rw [ht]; exact mem_filter.2 ⟨mem_univ _, (top_spec par rank R hR hrank S w hw).1⟩
  · intro hw
    obtain ⟨h1, h2, _⟩ := top_spec par rank R hR hrank S u hu
    obtain ⟨k, hk⟩ := (mem_filter.1 hw).2
    obtain ⟨j, hj⟩ := h1
    have e1 := eqv_of_anc par R hR S k w (hk ▸ h2)
    have e2 := eqv_of_anc par R hR S j u (hj ▸ h2)
    rw [hk] at e1; rw [hj] at e2
    exact Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e1)

include hrank in

theorem fragments_small (S : Finset (Fin n)) (k : ℕ)
    (hhit : ∀ v, k ≤ (sub par v).card → ∃ x ∈ S, x ∈ sub par v) :
    ∀ u, u ∉ Fsplit par R S → (frag par (Fsplit par R S) u).card < k := by
  intro u hu
  rw [frag_eq_sub_top par rank R hR hrank S u hu]
  by_contra h
  obtain ⟨x, hxS, hx⟩ := hhit _ (not_lt.1 h)
  exact no_sample_in_sub_top par rank R hR hrank S hu x hxS hx

end Forest

end

end MTSPFRE

end ASM23


section ASM24
-- from Solutions.S8.Model

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear

lemma avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma avg_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma avg_smul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_sum {Ω : Type*} [Fintype Ω] {β : Type*} (s : Finset β) (f : β → Ω → ℝ) :
    avg (fun ω => ∑ b ∈ s, f b ω) = ∑ b ∈ s, avg (f b) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

structure Inst (n : ℕ) where
  d : Fin n → Fin n → ℝ
  hd : DoublingMST.IsMetric d
  hn : 2 ≤ n
  E : Finset (Sym2 (Fin n))
  hE : DoublingMST.IsMSTOf d Finset.univ E
  T : MTSP814E.RTree (Fin n)
  hTE : MTSP811E.edges T = E

namespace Inst
variable {n : ℕ} (I : Inst n)

noncomputable def M : ℝ := DoublingMST.mstWeight I.d

noncomputable def Kv : ℝ := cutLP I.d Finset.univ

noncomputable def D : ℝ := I.M - I.Kv

noncomputable def nr : Finset (Fin n) := Finset.univ.erase I.T.root

noncomputable def vw (w : Sym2 (Fin n) → ℝ) (x : Fin n) : ℝ := w (MTSP811E.edgeOf I.T x)

lemma symm (u v : Fin n) : I.d u v = I.d v u := I.hd.2.1 u v

lemma treeWeight_le_M : ∑ e ∈ I.E, DoublingMST.edgeCost I.d e ≤ I.M := by
  refine le_csInf ⟨_, I.E, I.hE.1, rfl⟩ ?_
  rintro w ⟨T', hT', rfl⟩
  exact I.hE.2.2 T' hT' (Finset.subset_univ _)

end Inst

structure Core {n : ℕ} (I : Inst n) where
  S : Finset (Fin n)
  N : Finset (Fin n)

  hroot : I.T.root ∈ S
  r : ℝ
  hr : 0 < r

  hnet : ∀ v, ∃ u ∈ S ∪ N, I.d v u ≤ r
  θ : ℝ

  hstop : cutLP I.d (S ∪ N) - cutLP I.d S ≤ θ
  m : ℕ
  C : WeightedTree (Fin m)
  q : Fin n → Fin m
  hq : ∀ u v, C.dist (q u) (q v) ≤ I.d u v
  hleaf : ∀ c, (∀ y₁ y₂, C.G.Adj c y₁ → C.G.Adj c y₂ → y₁ = y₂) → ∃ s ∈ S, q s = c

  hCw : ∑ f ∈ C.G.edgeFinset, C.w f = cutLP I.d S

  μ : ℝ
  hmesh : ∀ f ∈ C.G.edgeSet, C.w f ≤ μ

namespace Core
variable {n : ℕ} {I : Inst n} (Co : Core I)

noncomputable def hullV : Finset (Fin n) :=
  I.nr.filter (fun x => MTSP811E.edgeOf I.T x ∈ hull I.E (Co.S ∪ Co.N))

noncomputable def att (v : Fin n) : Fin n := I.T.att Co.hullV v

def Hanging (x : Fin n) : Prop := x ≠ I.T.root ∧ x ∉ Co.hullV

def CoreVertex (u : Fin n) : Prop := u ∈ Co.S ∨ ∃ e ∈ hull I.E Co.S, u ∈ e

end Core

structure Cmp {n : ℕ} (I : Inst n) (Co : Core I) where
  w0 : Sym2 (Fin n) → ℝ
  h0 : IsDominatedShortening I.d I.E w0
  h0w : I.Kv - I.D ≤ ∑ e ∈ I.E, w0 e
  w1 : Sym2 (Fin n) → ℝ
  h1def : w1 = fun e => if e ∈ hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S then 0 else w0 e
  h1 : IsDominatedShortening I.d I.E w1
  h1w : I.Kv - 3 * I.D - Co.θ ≤ ∑ e ∈ I.E, w1 e
  Cs : WeightedTree (Fin Co.m)
  wS : Sym2 (Fin n) → ℝ
  hCsG : Cs.G = Co.C.G
  hCsle : ∀ f ∈ Co.C.G.edgeSet, Cs.w f ≤ Co.C.w f
  hS1 : ∀ e ∈ I.E, 0 ≤ wS e ∧ wS e ≤ w1 e
  hS3 : ∀ e ∈ I.E, e ∉ hull I.E Co.S → wS e = w1 e
  hShull : ∀ u v, s(u, v) ∈ hull I.E Co.S → wS s(u, v) = Cs.dist (Co.q u) (Co.q v)
  hSw : ∑ e ∈ hull I.E Co.S, wS e = ∑ f ∈ Co.C.G.edgeFinset, Cs.w f
  hdomC : ∀ u v, Cs.dist (Co.q u) (Co.q v) ≤ treeDist I.E wS u v
  heqC : ∀ u v, Co.CoreVertex u → Co.CoreVertex v → Cs.dist (Co.q u) (Co.q v) = treeDist I.E wS u v
  hB : ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cs.w f ≤ 6 * I.D + Co.θ
  hT1S : ∑ e ∈ I.E, (w1 e - wS e) ≤ 8 * I.D + Co.θ
  hS : IsDominatedShortening I.d I.E wS

namespace Cmp
variable {n : ℕ} {I : Inst n} {Co : Core I} (Cm : Cmp I Co)

noncomputable def wTot : ℝ := ∑ e ∈ I.E, Cm.wS e

noncomputable def wB : ℝ := ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f

noncomputable def ws (x : Fin n) : ℝ := I.vw Cm.wS x

noncomputable def Udisc (σ : ℝ) (x : Fin n) : ℕ := ⌊Cm.ws x / σ⌋₊

end Cmp

theorem exists_cmp {n : ℕ} (I : Inst n) (Co : Core I) : Nonempty (Cmp I Co) := by
  obtain ⟨w0, h0, h0w⟩ := lemma_4_3 I.d I.hd I.E I.hE
  obtain ⟨h1, -, h1w⟩ := lemma_5_2 I.d I.hd I.E I.hE w0 h0 Co.S Co.N Co.θ Co.hstop
  set w1 : Sym2 (Fin n) → ℝ := fun e => if e ∈ hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S then 0 else w0 e
    with hw1
  have h1wT := h1w h0w
  have hβ : ∑ e ∈ I.E, (DoublingMST.edgeCost I.d e - w1 e) ≤ 4 * I.D + Co.θ := by
    rw [Finset.sum_sub_distrib]
    have := I.treeWeight_le_M
    simp only [Inst.D, Inst.M, Inst.Kv] at this ⊢
    linarith
  obtain ⟨Cs, wS, hG, hle, hS1, hS3, hhull, hSw, hdom, heq, hB, hT, hS⟩ :=
    lemma_5_5 I.d I.hd I.E I.hE Co.S Co.C Co.q Co.hq Co.hleaf 0 (by rw [Co.hCw]; simp)
      w1 h1 (4 * I.D + Co.θ) hβ
  refine ⟨{
      w0 := w0, h0 := h0, h0w := h0w, w1 := w1, h1def := rfl, h1 := h1, h1w := h1wT
      Cs := Cs, wS := wS, hCsG := hG, hCsle := hle, hS1 := hS1, hS3 := hS3, hShull := hhull
      hSw := hSw, hdomC := hdom, heqC := heq, hB := ?_, hT1S := ?_, hS := hS }⟩
  · simp only [Inst.D, Inst.M, Inst.Kv] at hB ⊢; linarith
  · simp only [Inst.D, Inst.M, Inst.Kv] at hT ⊢; linarith

structure CellDec {n : ℕ} {I : Inst n} (Co : Core I) where
  cells : Finset (Finset (Fin Co.m))
  buffer : Finset (Finset (Fin Co.m))
  hbuf : buffer ⊆ cells
  hconn : ∀ P ∈ cells, (Co.C.G.induce (P : Set (Fin Co.m))).Preconnected
  hedge : ∀ a b, Co.C.G.Adj a b → ∃! P, P ∈ cells ∧ a ∈ P ∧ b ∈ P
  hcellEdge : ∀ P ∈ cells, ∃ a b, Co.C.G.Adj a b ∧ a ∈ P ∧ b ∈ P

  cellOf : Fin n → Finset (Fin Co.m)
  hcellOf : ∀ v, cellOf v ∈ cells ∧ Co.q v ∈ cellOf v

  hint : ∀ P ∈ cells, P ∉ buffer → ∃ p₁ p₂, p₁ ≠ p₂ ∧ P = (Co.C.path p₁ p₂).support.toFinset ∧
    ∀ p, (p ∈ P ∧ ∃ R ∈ cells, R ≠ P ∧ p ∈ R) ↔ (p = p₁ ∨ p = p₂)

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co)

abbrev Idx : Type := {P : Finset (Fin Co.m) // P ∈ Δ.cells}

def nodes : Δ.Idx → Finset (Fin Co.m) := Subtype.val

def cell (v : Fin n) : Δ.Idx := ⟨Δ.cellOf v, (Δ.hcellOf v).1⟩

noncomputable def ports : Finset (Fin Co.m) :=
  Finset.univ.filter (fun p => ∃ P ∈ Δ.cells, ∃ R ∈ Δ.cells, P ≠ R ∧ p ∈ P ∧ p ∈ R)

def Port (P : Δ.Idx) (p : Fin Co.m) : Prop := MTSPGLE.IsPort Δ.nodes P p

noncomputable def wP (P : Δ.Idx) : ℝ := MTSPRCE.cellWeight Co.C Δ.nodes P

noncomputable def VP (P : Δ.Idx) : Finset (Fin n) := Finset.univ.filter (fun v => Δ.cell v = P)

lemma hconn' : ∀ P : Δ.Idx, (Co.C.G.induce (Δ.nodes P : Set (Fin Co.m))).Preconnected :=
  fun P => Δ.hconn P.1 P.2

lemma hedge' : ∀ a b, Co.C.G.Adj a b → ∃! P : Δ.Idx, a ∈ Δ.nodes P ∧ b ∈ Δ.nodes P := by
  intro a b hab
  obtain ⟨P, ⟨hP, ha, hb⟩, huniq⟩ := Δ.hedge a b hab
  refine ⟨⟨P, hP⟩, ⟨ha, hb⟩, fun R hR => Subtype.ext (huniq R.1 ⟨R.2, hR.1, hR.2⟩)⟩

lemma hcell' : ∀ v, Co.q v ∈ Δ.nodes (Δ.cell v) := fun v => (Δ.hcellOf v).2

lemma hcellEdge' : ∀ P : Δ.Idx, ∃ a b, Co.C.G.Adj a b ∧ a ∈ Δ.nodes P ∧ b ∈ Δ.nodes P :=
  fun P => Δ.hcellEdge P.1 P.2

lemma port_iff (P : Δ.Idx) (p : Fin Co.m) :
    Δ.Port P p ↔ (p ∈ P.1 ∧ ∃ R ∈ Δ.cells, R ≠ P.1 ∧ p ∈ R) := by
  constructor
  · rintro ⟨hp, R, hRP, hR⟩
    exact ⟨hp, R.1, R.2, fun h => hRP (Subtype.ext h), hR⟩
  · rintro ⟨hp, R, hR, hRP, hpR⟩
    exact ⟨hp, ⟨R, hR⟩, fun h => hRP (congrArg Subtype.val h), hpR⟩

lemma interval_of_not_buffer (P : Δ.Idx) (hP : P.1 ∉ Δ.buffer) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ MTSPRCE.IsInterval Co.C Δ.nodes P p₁ p₂ ∧ Δ.Port P p₁ ∧ Δ.Port P p₂ ∧
      ∀ p, Δ.Port P p → p = p₁ ∨ p = p₂ := by
  obtain ⟨p₁, p₂, hne, hI, hports⟩ := Δ.hint P.1 P.2 hP
  refine ⟨p₁, p₂, hne, hI, ?_, ?_, fun p hp => (hports p).mp ((Δ.port_iff P p).mp hp)⟩
  · exact (Δ.port_iff P p₁).mpr ((hports p₁).mpr (Or.inl rfl))
  · exact (Δ.port_iff P p₂).mpr ((hports p₂).mpr (Or.inr rfl))

end CellDec

structure PortDensity {n : ℕ} {I : Inst n} (Co : Core I) {Ω : Type*} [Fintype Ω] (dec : Ω → CellDec Co)
    (ℓ δ βbuf κ : ℝ) : Prop where

  pd_path : ∀ x y : Fin Co.m,
    avg (fun ω => (((dec ω).ports.filter (fun p => p ∈ (Co.C.path x y).support)).card : ℝ)) ≤
      3 * Co.C.dist x y / ℓ + δ

  pd_ball : ∀ (x : Fin Co.m) (ρ : ℝ), 0 ≤ ρ → 2 * ρ < ℓ →
    avg (fun ω => (((dec ω).ports.filter (fun p => Co.C.dist x p ≤ ρ)).card : ℝ)) ≤ 6 * ρ / ℓ + δ

  int_len : ∀ ω (P : (dec ω).Idx), P.1 ∉ (dec ω).buffer → (dec ω).wP P ≤ ℓ

  buf_len : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∈ (dec ω).buffer), (dec ω).wP P ≤ βbuf

  int_count : ∀ ω, ((Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∉ (dec ω).buffer)).card : ℝ) ≤
    cutLP I.d Co.S / ℓ + κ

structure Par where
  ℓ : ℝ
  Q : ℝ
  lam : ℝ
  na : ℝ
  σ : ℝ

structure ParOK {n : ℕ} {I : Inst n} (Co : Core I) (pr : Par) (δ : ℝ) : Prop where
  hℓ : 0 < pr.ℓ
  hQ : 0 < pr.Q
  hlam : 1 ≤ pr.lam
  hna : 0 < pr.na
  hnan : pr.na ≤ n
  hσ : 0 < pr.σ
  hδ : 0 ≤ δ
  h12 : 12 * Co.r < pr.ℓ
  h2lam : 2 * pr.lam * Co.r < pr.ℓ
  hμ : Co.μ < 3 * Co.r

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co) (pr : Par)

noncomputable def pop (P : Δ.Idx) : ℕ := (Δ.VP P).card

noncomputable def mPc (P : Δ.Idx) : ℝ := MTSPPME.mP I.d Co.C Co.q Δ.nodes Δ.cell P

def Contracted (P : Δ.Idx) : Prop :=
  P.1 ∈ Δ.buffer ∨ pr.na ≤ (Δ.pop P : ℝ) ∨ pr.Q * pr.ℓ < Δ.mPc P

def GuardedReg (v : Fin n) : Prop :=
  ¬ Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ 6 * Co.r

def GuardedCon (v : Fin n) : Prop :=
  Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ pr.lam * Co.r

def Crossing (x : Fin n) : Prop := Co.Hanging x ∧ Δ.cellOf x ≠ Δ.cellOf (I.T.par x)

noncomputable def Zc : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ x, Δ.Crossing x ∧ y ∈ I.T.up (Co.att x) x)

noncomputable def Zg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedReg pr v ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def Zg' : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedCon pr v ∧
    (y ∈ I.T.up (Co.att v) v ∨ (Co.Hanging y ∧ (y = v ∨ I.T.par y = v))))

noncomputable def Zreg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, ¬ Δ.Contracted pr (Δ.cell v) ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def H : Finset (Fin n) := Co.hullV ∪ Δ.Zc ∪ Δ.Zg' pr ∪ Δ.Zreg pr

variable {Δ} (Cm : Cmp I Co)

noncomputable def RP (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPreg (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPcon (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def wBP (P : Δ.Idx) : ℝ :=
  ∑ g ∈ Co.C.G.edgeFinset.filter (MTSPGLE.Inside Δ.nodes P), (Co.C.w g - Cm.Cs.w g)

noncomputable def guardSeg (P : Δ.Idx) (p : Fin Co.m) : Finset (Sym2 (Fin Co.m)) :=
  Co.C.G.edgeFinset.filter (fun f => MTSPGLE.Inside Δ.nodes P f ∧ ∀ z ∈ f, Co.C.dist z p ≤ 6 * Co.r)

def Damaged (P : Δ.Idx) : Prop :=
  ¬ Δ.Contracted pr P ∧ ∃ p, Δ.Port P p ∧ ∑ f ∈ Δ.guardSeg P p, Cm.Cs.w f < 3 * Co.r

def Feasible (P : Δ.Idx) {k : ℕ} (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k) :
    Prop :=
  MTSPRCE.Feasible I.d Co.C Co.q Δ.nodes Δ.cell P t ev ep

def IsKPBound (P : Δ.Idx) (KP : ℝ) : Prop :=
  ∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k),
    Δ.Feasible P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP

end CellDec

theorem KP_ge_wP {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co) (P : Δ.Idx) (hP : P.1 ∉ Δ.buffer)
    (KP : ℝ) (hKP : Δ.IsKPBound P KP) : Δ.wP P ≤ KP := by
  obtain ⟨p₁, p₂, -, hI, -⟩ := Δ.interval_of_not_buffer P hP
  have h := (MTSPRCE.interval_KP_ge I.d Co.C Co.q Δ.nodes Δ.cell P p₁ p₂ hI (Δ.hconn' P) Δ.hedge'
    Δ.hcell' (fun c hc => by obtain ⟨s, -, hs⟩ := Co.hleaf c hc; exact ⟨s, hs⟩) Co.hq).2 KP hKP
  rw [CellDec.wP, MTSPRCE.cellWeight_interval Co.C Δ.nodes hI]
  exact h

structure Frags {n : ℕ} (I : Inst n) (Co : Core I) where
  Sroot : Finset (Fin n)
  Ssplit : Finset (Fin n)
  parR : Fin n → Fin n
  rank : Fin n → ℕ
  hR : ∀ r ∈ Sroot, parR r = r
  hrank : ∀ v, v ∉ Sroot → rank (parR v) < rank v

  hsubT : ∀ v, v ∉ Sroot → s(v, parR v) ∈ I.E

  hbase : Sroot ∪ Ssplit ⊆ Co.S

  hcompat : ∀ v, v ∉ MTSPFRE.Fsplit parR Sroot Ssplit → parR v = I.T.par v

noncomputable def cDam (r ℓ δ μ : ℝ) : ℝ := (36 * r / ℓ + δ) * ℓ / (3 * r - μ)

noncomputable def errBudget (n : ℕ) (M KS r ℓ lam na δ βbuf κ : ℝ) : ℝ :=
  r * (3 * M / ℓ + n * δ) + n * r * (36 * r / ℓ + δ) + 3 * n * r * (6 * lam * r / ℓ + δ) +
    12 * r * (KS / ℓ + κ) + βbuf + n * ℓ / na

end MTSPS8E

end ASM24


section ASM25
-- from Solutions.Sol_GM_maximal_matching_half

namespace MTSPKV

open Finset GraphMatching

section Matching

variable {W : Type*}

theorem isMatching_empty (H : SimpleGraph W) : IsMatching H ∅ := by
  simp [IsMatching]

variable [Fintype W] {H : SimpleGraph W}

theorem card_le_matchingNumber {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, hM⟩)

theorem exists_matching_card (H : SimpleGraph W) :
    ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H))
    ⟨∅, mem_filter.2 ⟨mem_univ _, isMatching_empty H⟩⟩ Finset.card
  exact ⟨M, (mem_filter.1 hM).2, h.symm⟩

theorem vcNumber_le {C : Finset W} (hC : IsVC H C) : vcNumber H ≤ C.card := by
  classical
  unfold vcNumber
  exact Nat.find_min' _ ⟨C, hC, rfl⟩

theorem exists_vc_card (H : SimpleGraph W) : ∃ C, IsVC H C ∧ C.card = vcNumber H := by
  classical
  unfold vcNumber
  exact Nat.find_spec (⟨_, univ, isVC_univ H, rfl⟩ : ∃ n, ∃ C : Finset W, IsVC H C ∧ C.card = n)

theorem card_le_sum_of_frac {M : Finset (Sym2 W)} (hM : IsMatching H M) (Y : W → ℝ)
    (hY0 : ∀ x, 0 ≤ Y x) (hY : ∀ x z, H.Adj x z → 1 ≤ Y x + Y z) :
    (M.card : ℝ) ≤ ∑ x, Y x := by
  classical
  let F : Sym2 W → Finset W := fun e => univ.filter (· ∈ e)
  have h1 : ∀ e ∈ M, (1 : ℝ) ≤ ∑ x ∈ F e, Y x := by
    intro e he
    have hE := hM.1 e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : H.Adj a b := hE
      have hne : a ≠ b := hab.ne
      have : F s(a, b) = {a, b} := by
        ext x; simp [F]
      rw [this, sum_pair hne]
      exact hY a b hab
  have hdisj : (M : Set (Sym2 W)).PairwiseDisjoint F := by
    intro e he f hf hef
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [F, mem_filter, mem_univ, true_and] at hx hx'
    exact hM.2 e he f hf hef x hx hx'
  calc (M.card : ℝ) = ∑ _e ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ M, ∑ x ∈ F e, Y x := sum_le_sum h1
    _ = ∑ x ∈ M.biUnion F, Y x := (sum_biUnion hdisj).symm
    _ ≤ ∑ x, Y x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hY0 x)

theorem matching_le_vc {M : Finset (Sym2 W)} {C : Finset W} (hM : IsMatching H M)
    (hC : IsVC H C) : M.card ≤ C.card := by
  classical
  have := card_le_sum_of_frac hM (fun x => if x ∈ C then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
    (fun x z hxz => by
      rcases hC x z hxz with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num)
  rw [sum_boole] at this
  have hC' : (univ.filter (· ∈ C)) = C := by ext; simp
  rw [hC'] at this
  exact_mod_cast this

theorem matchingNumber_le_vcNumber (H : SimpleGraph W) : matchingNumber H ≤ vcNumber H := by
  obtain ⟨M, hM, hMc⟩ := exists_matching_card H
  obtain ⟨C, hC, hCc⟩ := exists_vc_card H
  rw [← hMc, ← hCc]
  exact matching_le_vc hM hC

end Matching

section Konig

variable {V : Type*} [Fintype V]

theorem konig (H : SimpleGraph (Bool × V))
    (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) :
    vcNumber H = matchingNumber H := by
  classical
  let N : Finset V → Finset V := fun A =>
    univ.filter (fun v => ∃ u ∈ A, H.Adj (false, u) (true, v))
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image (univ : Finset (Finset V))
    (fun B => (B.card : ℤ) - (N B).card) univ_nonempty
  have hN0 : N ∅ = ∅ := by ext; simp [N]
  have hk : (N A).card ≤ A.card := by
    have := hA ∅ (mem_univ _)
    simp only [hN0, card_empty, Nat.cast_zero, sub_zero] at this
    omega
  set k := A.card - (N A).card with hkdef

  have hvc : vcNumber H ≤ Fintype.card V - k := by
    let C : Finset (Bool × V) := Aᶜ.image (Prod.mk false) ∪ (N A).image (Prod.mk true)
    have hC : IsVC H C := by
      rintro ⟨a, u⟩ ⟨b, v⟩ huv
      have hab := hH a u b v huv
      cases a <;> cases b
      · exact absurd rfl hab
      · by_cases hu : u ∈ A
        · right; simp only [C, mem_union, mem_image]
          right; exact ⟨v, by simp [N]; exact ⟨u, hu, huv⟩, rfl⟩
        · left; simp only [C, mem_union, mem_image]
          left; exact ⟨u, by simpa using hu, rfl⟩
      · by_cases hv : v ∈ A
        · left; simp only [C, mem_union, mem_image]
          right; exact ⟨u, by simp [N]; exact ⟨v, hv, huv.symm⟩, rfl⟩
        · right; simp only [C, mem_union, mem_image]
          left; exact ⟨v, by simpa using hv, rfl⟩
      · exact absurd rfl hab
    have hcard : C.card ≤ Fintype.card V - A.card + (N A).card := by
      calc C.card ≤ (Aᶜ.image (Prod.mk false)).card + ((N A).image (Prod.mk true)).card :=
            card_union_le _ _
        _ ≤ Aᶜ.card + (N A).card := add_le_add card_image_le card_image_le
        _ = _ := by rw [card_compl]
    have := vcNumber_le hC
    have hAV : A.card ≤ Fintype.card V := card_le_univ A
    omega

  let t : V → Finset (V ⊕ Fin k) := fun u => (N {u}).disjSum univ
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · simp
    have hsub : (N s).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      intro x hx
      rcases x with v | j
      · rw [inl_mem_disjSum] at hx
        simp only [N, mem_filter, mem_univ, true_and] at hx
        obtain ⟨u, hu, huv⟩ := hx
        exact mem_biUnion.2 ⟨u, hu, by simp [t, N, huv]⟩
      · exact mem_biUnion.2 ⟨u0, hu0, by simp [t]⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 : (s.card : ℤ) - (N s).card ≤ A.card - (N A).card := hA s (mem_univ _)
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let h : V → V := fun u => Sum.elim id (fun _ => u) (f u)
  let Q := univ.filter (fun u => (f u).isLeft = true)
  have hQ : ∀ u ∈ Q, f u = Sum.inl (h u) := by
    intro u hu
    simp only [Q, mem_filter, mem_univ, true_and] at hu
    simp only [h]
    rcases hfu : f u with v | j
    · rfl
    · rw [hfu] at hu; simp at hu
  have hQR : Fintype.card V - k ≤ Q.card := by
    have h1 : Q.card + (univ.filter (fun u => ¬ (f u).isLeft = true)).card = univ.card :=
      card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => (f u).isLeft = true)
    have h2 : (univ.filter (fun u => ¬ (f u).isLeft = true)).card ≤ k := by
      have := card_le_card_of_injOn (s := univ.filter (fun u => ¬ (f u).isLeft = true))
        (t := (univ : Finset (Fin k)).map Function.Embedding.inr) f
        (by
          intro u hu
          have hu : ¬ (f u).isLeft = true := by simpa using hu
          simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range,
            Function.Embedding.inr_apply]
          rcases hfu : f u with v | j
          · rw [hfu] at hu; simp at hu
          · exact ⟨j, rfl⟩)
        (hfinj.injOn)
      simpa using this
    rw [card_univ] at h1
    omega
  let M : Finset (Sym2 (Bool × V)) := Q.image (fun u => s((false, u), (true, h u)))
  have hMcard : M.card = Q.card := by
    apply card_image_of_injOn
    intro u _ u' _ huu
    simp only at huu
    rw [Sym2.eq_iff] at huu
    simp at huu
    exact huu.1
  have hM : IsMatching H M := by
    constructor
    · intro e he
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      have := hft u
      rw [hQ u hu] at this
      simp only [t, inl_mem_disjSum, N, mem_filter, mem_univ, true_and, mem_singleton,
        exists_eq_left] at this
      exact this
    · intro e he e' he' hne x hx hx'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨u', hu', rfl⟩ := mem_image.1 he'
      have huu : u ≠ u' := by rintro rfl; exact hne rfl
      have hhu : h u ≠ h u' := by
        intro hh
        apply huu
        apply hfinj
        rw [hQ u hu, hQ u' hu', hh]
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> simp_all
  have := card_le_matchingNumber hM
  have := matchingNumber_le_vcNumber H
  omega

theorem konig_doubleCover (G : SimpleGraph V) :
    vcNumber (doubleCover G) = matchingNumber (doubleCover G) :=
  konig _ (fun a u b v h => ((doubleCover_adj G a b u v).1 h).1)

end Konig

section FracVC

variable {V : Type*} [Fintype V]

theorem matchingNumber_le_two_mul_sum {G : SimpleGraph V} {y : V → ℝ} (hy : IsFracVC G y) :
    (matchingNumber (doubleCover G) : ℝ) ≤ 2 * ∑ v, y v := by
  obtain ⟨M, hM, hMc⟩ := exists_matching_card (doubleCover G)
  have := card_le_sum_of_frac hM (fun p => y p.2) (fun p => (hy.1 p.2).1)
    (fun p q hpq => hy.2 _ _ ((doubleCover_adj G _ _ _ _).1 hpq).2)
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hMc] at this
  linarith

end FracVC

end MTSPKV

end ASM25


section ASM26
-- from Solutions.PL.Peel

namespace MTSPPL

open Finset GraphMatching

variable {W : Type*} [Fintype W] [DecidableEq W]

def delVerts (H : SimpleGraph W) (R : Finset W) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ x ∉ R ∧ y ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

lemma card_le_matchingNumber' {H : SimpleGraph W} {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (by simp [hM])

lemma exists_max_matching (H : SimpleGraph W) : ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, hc⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H)) ⟨∅, by simp [IsMatching]⟩ Finset.card
  exact ⟨M, (mem_filter.mp hM).2, hc.symm⟩

theorem matchingNumber_delVerts (H : SimpleGraph W) (R : Finset W) :
    matchingNumber H ≤ matchingNumber (delVerts H R) + R.card := by
  classical
  obtain ⟨M, hM, hc⟩ := exists_max_matching H

  set MR := M.filter (fun e => ∃ x ∈ R, x ∈ e)
  set M' := M.filter (fun e => ¬ ∃ x ∈ R, x ∈ e)
  have hsplit : M.card = MR.card + M'.card := by
    exact (Finset.card_filter_add_card_filter_not _).symm

  have hM' : IsMatching (delVerts H R) M' := by
    refine ⟨fun e he => ?_, fun e he f hf hef x hx => hM.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hef x hx⟩
    have heM := (mem_filter.mp he).1
    have hnot := (mem_filter.mp he).2
    have hE := hM.1 e heM
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet] at hE ⊢
      refine ⟨hE, fun ha => hnot ⟨a, ha, Sym2.mem_mk_left a b⟩, fun hb => hnot ⟨b, hb, Sym2.mem_mk_right a b⟩⟩

  have hMR : MR.card ≤ R.card := by
    have : ∀ e ∈ MR, ∃ x ∈ R, x ∈ e := fun e he => (mem_filter.mp he).2
    choose g hgR hge using this
    let g' : MR → R := fun e => ⟨g e.1 e.2, hgR e.1 e.2⟩
    have hinj : Function.Injective g' := by
      intro e f hgf
      simp only [g', Subtype.mk.injEq] at hgf
      by_contra hne
      have hne' : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
      exact hM.2 e.1 (mem_filter.mp e.2).1 f.1 (mem_filter.mp f.2).1 hne' (g e.1 e.2) (hge e.1 e.2)
        (hgf ▸ hge f.1 f.2)
    simpa using Fintype.card_le_of_injective g' hinj
  have := card_le_matchingNumber' hM'
  omega

end MTSPPL

end ASM26


section ASM27
-- from Solutions.PEEL.Peeling

namespace MTSPPEELE

open Finset GraphMatching MTSPPL

variable {W : Type*} [Fintype W] [DecidableEq W]

variable (G : SimpleGraph W) [DecidableRel G.Adj]

def Inv (s : PState W) : Prop :=
  s.X = s.I ∪ s.NI ∧ ∀ i ∈ s.I, ∀ v, G.Adj i v → v ∈ s.NI

omit [Fintype W] [DecidableRel G.Adj] in
lemma inv_init : Inv G (init : PState W) := by simp [Inv, init]

lemma inv_step {s : PState W} (h : Inv G s) (u : W) : Inv G (step G s u) := by
  unfold step
  split_ifs with hu
  · exact h
  · obtain ⟨hX, hN⟩ := h
    refine ⟨?_, ?_⟩
    · show s.X ∪ insert u (nbr G u) = insert u s.I ∪ (s.NI ∪ (nbr G u \ s.X))
      rw [hX]; ext v; simp only [mem_union, mem_insert, mem_sdiff]; tauto
    · intro i hi v hv
      change i ∈ insert u s.I at hi
      change v ∈ s.NI ∪ (nbr G u \ s.X)
      rcases mem_insert.1 hi with rfl | hi
      · by_cases hvX : v ∈ s.X
        · rw [hX] at hvX
          rcases mem_union.1 hvX with hvI | hvN
          · exact absurd (hX ▸ mem_union_right _ (hN v hvI i hv.symm)) hu
          · exact mem_union_left _ hvN
        · exact mem_union_right _ (by simp [nbr, hv, hvX])
      · exact mem_union_left _ (hN i hi v hv)

lemma inv_runFrom : ∀ (T : ℕ) (s : PState W) (f : Fin T → W), Inv G s → Inv G (runFrom G T s f)
  | 0, _, _, h => h
  | T + 1, _, f, h => inv_runFrom T _ _ (inv_step G h (f 0))

lemma inv_run (T : ℕ) (f : Fin T → W) : Inv G (run G T f) :=
  inv_runFrom G T _ f (inv_init G)

omit [Fintype W] [DecidableRel G.Adj] in
lemma delVerts_eq_of_inv {s : PState W} (h : Inv G s) : delVerts G s.X = delVerts G s.NI := by
  ext x y
  show (G.Adj x y ∧ x ∉ s.X ∧ y ∉ s.X) ↔ (G.Adj x y ∧ x ∉ s.NI ∧ y ∉ s.NI)
  rw [h.1]
  constructor
  · rintro ⟨ha, hx, hy⟩
    exact ⟨ha, fun h' => hx (mem_union_right _ h'), fun h' => hy (mem_union_right _ h')⟩
  · rintro ⟨ha, hx, hy⟩
    refine ⟨ha, ?_, ?_⟩
    · simp only [mem_union, not_or]; exact ⟨fun hxI => hy (h.2 x hxI y ha), hx⟩
    · simp only [mem_union, not_or]; exact ⟨fun hyI => hx (h.2 y hyI x ha.symm), hy⟩

omit [DecidableRel G.Adj] in
theorem matchingNumber_le_peel {s : PState W} (h : Inv G s) :
    matchingNumber G ≤ matchingNumber (delVerts G s.X) + s.NI.card := by
  rw [delVerts_eq_of_inv G h]; exact matchingNumber_delVerts G s.NI

omit [DecidableRel G.Adj] in
theorem matchingNumber_peel_add_le {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    matchingNumber (delVerts G s.X) + (s.NI ∩ C).card ≤ C.card := by
  obtain ⟨M, hM, hc⟩ := exists_max_matching (delVerts G s.X)
  have hVC : IsVC (delVerts G s.X) (C \ s.X) := by
    rintro x y ⟨ha, hx, hy⟩
    rcases hC x y ha with h' | h'
    · exact Or.inl (mem_sdiff.2 ⟨h', hx⟩)
    · exact Or.inr (mem_sdiff.2 ⟨h', hy⟩)
  have h1 := MTSPKV.matching_le_vc hM hVC
  have hsub : s.NI ∩ C ⊆ C ∩ s.X := fun v hv =>
    mem_inter.2 ⟨(mem_inter.1 hv).2, h.1 ▸ mem_union_right _ (mem_inter.1 hv).1⟩
  have h2 := card_sdiff_add_card_inter C s.X
  have h3 := card_le_card hsub
  omega

def sgn (C : Finset W) (v : W) : ℤ := if v ∈ C then 1 else -1

def phi (C : Finset W) (s : PState W) : ℤ := ∑ v ∈ s.NI, sgn C v

omit [Fintype W] in
lemma sum_sgn (S C : Finset W) : ∑ v ∈ S, sgn C v = ((S ∩ C).card : ℤ) - (S \ C).card := by
  rw [← sum_filter_add_sum_filter_not S (· ∈ C), filter_mem_eq_inter,
    show S.filter (fun v => v ∉ C) = S \ C from by ext; simp]
  have e1 : ∑ x ∈ S ∩ C, sgn C x = ∑ x ∈ S ∩ C, (1 : ℤ) :=
    sum_congr rfl fun v hv => if_pos (mem_inter.1 hv).2
  have e2 : ∑ x ∈ S \ C, sgn C x = ∑ x ∈ S \ C, (-1 : ℤ) :=
    sum_congr rfl fun v hv => if_neg (mem_sdiff.1 hv).2
  rw [e1, e2]
  simp; ring

lemma key_nonneg (X C : Finset W) (hC : IsVC G C) :
    0 ≤ ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) := by
  set S := ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) with hS
  have h1 : S = ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C u else 0) := by
    rw [hS, Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩ rfl rfl
  have h2 : S + S = ∑ u, ∑ v,
      (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v + sgn C u else 0) := by
    nth_rewrite 2 [h1]
    rw [hS, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have h3 : 0 ≤ S + S := by
    rw [h2]
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    split_ifs with h
    · rcases hC u v h.2.2 with hu | hv
      · simp only [sgn, hu, if_true]; split_ifs <;> norm_num
      · simp only [sgn, hv, if_true]; split_ifs <;> norm_num
    · exact le_rfl
  linarith

lemma phi_step {s : PState W} (h : Inv G s) (C : Finset W) (u : W) :
    phi C (step G s u) =
      phi C s + ∑ v, (if u ∉ s.X ∧ v ∉ s.X ∧ G.Adj u v then sgn C v else 0) := by
  unfold step
  split_ifs with hu
  · simp [hu]
  · show ∑ v ∈ s.NI ∪ (nbr G u \ s.X), sgn C v = _
    rw [sum_union]
    · rw [phi, ← sum_filter]
      congr 2
      ext v; simp [nbr, hu, and_comm]
    · rw [disjoint_left]
      intro v hv hv'
      exact (mem_sdiff.1 hv').2 (h.1 ▸ mem_union_right _ hv)

lemma sum_phi_step {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    (Fintype.card W : ℤ) * phi C s ≤ ∑ u, phi C (step G s u) := by
  rw [sum_congr rfl (fun u _ => phi_step G h C u), sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have := key_nonneg G s.X C hC
  linarith

omit [DecidableEq W] in
lemma sum_fin_succ {β : Type*} [AddCommMonoid β] (T : ℕ) (g : (Fin (T + 1) → W) → β) :
    ∑ f, g f = ∑ u, ∑ f' : Fin T → W, g (Fin.cons u f') := by
  rw [← Fintype.sum_prod_type' (f := fun u f' => g (Fin.cons u f'))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => W)) _ _ (fun _ => rfl)).symm

lemma sum_phi_runFrom {C : Finset W} (hC : IsVC G C) : ∀ (T : ℕ) (s : PState W), Inv G s →
    (Fintype.card W : ℤ) ^ T * phi C s ≤ ∑ f : Fin T → W, phi C (runFrom G T s f)
  | 0, s, _ => by simp [runFrom]
  | T + 1, s, h => by
    rw [sum_fin_succ]
    simp only [runFrom, Fin.cons_zero, Fin.tail_cons]
    calc (Fintype.card W : ℤ) ^ (T + 1) * phi C s
        = (Fintype.card W : ℤ) ^ T * ((Fintype.card W : ℤ) * phi C s) := by ring
      _ ≤ (Fintype.card W : ℤ) ^ T * ∑ u, phi C (step G s u) :=
          mul_le_mul_of_nonneg_left (sum_phi_step G h hC) (by positivity)
      _ = ∑ u, (Fintype.card W : ℤ) ^ T * phi C (step G s u) := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun u _ => sum_phi_runFrom hC T _ (inv_step G h u)

theorem part3 (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI \ C).card ≤ ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := by
  have h := sum_phi_runFrom G hC T init (inv_init G)
  have h0 : phi C (init : PState W) = 0 := by simp [phi, init]
  rw [h0, mul_zero] at h
  simp only [run, phi, sum_sgn, sum_sub_distrib] at h ⊢
  have h' : ((∑ f : Fin T → W, ((runFrom G T init f).NI \ C).card : ℕ) : ℤ) ≤
      ((∑ f : Fin T → W, ((runFrom G T init f).NI ∩ C).card : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

omit [DecidableEq W] in
lemma card_tuples (T : ℕ) : Fintype.card (Fin T → W) = Fintype.card W ^ T := by
  simp

theorem part4_upper_vc (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)) ≤
      Fintype.card W ^ T * (2 * C.card) := by
  have hpt : ∀ f : Fin T → W,
      (run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card ≤ 2 * C.card + ((run G T f).NI \ C).card := by
    intro f
    have h1 := matchingNumber_peel_add_le G (inv_run G T f) hC
    have h2 := card_inter_add_card_sdiff (run G T f).NI C
    omega
  have hsum := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin T → W))) => hpt f)
  have e1 : ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card) =
      ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X))
        + ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := sum_add_distrib
  have e2 : ∑ f : Fin T → W, (2 * C.card + ((run G T f).NI \ C).card) =
      Fintype.card W ^ T * (2 * C.card) + ∑ f : Fin T → W, ((run G T f).NI \ C).card := by
    rw [sum_add_distrib, sum_const, card_univ, card_tuples, smul_eq_mul]
  have h3 := part3 G T hC
  omega

end MTSPPEELE

end ASM27


section ASM30
-- from Solutions.PK.Base

namespace MTSPPK
open Finset CombOpt.SpanningTree MetricTSPSublinear

variable {n : ℕ}

abbrev gr (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))

noncomputable def ofWalk {G : SimpleGraph (Fin n)} :
    {u v : Fin n} → G.Walk u v → (DoublingMST.completeGraph n).Walk u v
  | _, _, SimpleGraph.Walk.nil => Graph.Walk.nil _
  | u, _, SimpleGraph.Walk.cons (v := w) _ p => Graph.Walk.cons s(u, w) rfl (ofWalk p)

lemma ofWalk_edges {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) :
    (ofWalk p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofWalk, Graph.Walk.edges, SimpleGraph.Walk.edges_cons, ih]

lemma ofWalk_support {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) :
    (ofWalk p).support = p.support := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofWalk, Graph.Walk.support, SimpleGraph.Walk.support_cons, ih]

noncomputable def toWalk (G : SimpleGraph (Fin n)) :
    {u v : Fin n} → (p : (DoublingMST.completeGraph n).Walk u v) →
      (∀ e ∈ p.edges, e ∈ G.edgeSet) → G.Walk u v
  | _, _, Graph.Walk.nil _, _ => SimpleGraph.Walk.nil
  | _, _, Graph.Walk.cons e h p, hp =>
      SimpleGraph.Walk.cons
        (by
          have he : e ∈ G.edgeSet := hp e (by simp [Graph.Walk.edges])
          have h' : e = _ := h
          rw [h'] at he
          exact (SimpleGraph.mem_edgeSet G).mp he)
        (toWalk G p (fun e' he' => hp e' (by simp [Graph.Walk.edges, he'])))

lemma toWalk_edges (G : SimpleGraph (Fin n)) {u v : Fin n}
    (p : (DoublingMST.completeGraph n).Walk u v) (hp : ∀ e ∈ p.edges, e ∈ G.edgeSet) :
    (toWalk G p hp).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    have h' : e = _ := h
    rw [toWalk, SimpleGraph.Walk.edges_cons, Graph.Walk.edges, ih, h']

lemma toWalk_support (G : SimpleGraph (Fin n)) {u v : Fin n}
    (p : (DoublingMST.completeGraph n).Walk u v) (hp : ∀ e ∈ p.edges, e ∈ G.edgeSet) :
    (toWalk G p hp).support = p.support := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    rw [toWalk, SimpleGraph.Walk.support_cons, Graph.Walk.support, ih]

lemma tail_nodup_of_dropLast_nodup {α : Type*} (v : α) (t : List α) (ht : t ≠ [])
    (hlast : t.getLast ht = v) (h : (v :: t).dropLast.Nodup) : t.Nodup := by
  rw [List.dropLast_cons_of_ne_nil ht] at h
  have ht' : t = t.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast ht]
    rw [hlast]
  rw [ht']
  exact (List.perm_append_singleton v t.dropLast).nodup_iff.mpr h

lemma mem_of_mem_edgeSet {F : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (h : e ∈ (gr F).edgeSet) : e ∈ F := by
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h
  exact h.1

lemma reachIn_iff {F : Finset (Sym2 (Fin n))} {u v : Fin n} :
    reachIn F u v ↔ (gr F).Reachable u v := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c e h p ih =>
      have h' : e = s(a, b) := h
      have heF : e ∈ F := hp e (by simp [Graph.Walk.edges])
      have hrest := ih (fun e' he' => hp e' (by simp [Graph.Walk.edges, he']))
      by_cases hab : a = b
      · subst hab; exact hrest
      · refine SimpleGraph.Reachable.trans ?_ hrest
        apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨by rw [← h']; exact heF, hab⟩
  · rintro ⟨q⟩
    refine ⟨ofWalk q, fun e he => ?_⟩
    rw [ofWalk_edges] at he
    exact mem_of_mem_edgeSet (q.edges_subset_edgeSet he)

lemma gr_mono {F1 F2 : Finset (Sym2 (Fin n))} (h : F1 ⊆ F2) : gr F1 ≤ gr F2 :=
  SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h)

lemma gr_insert (F : Finset (Sym2 (Fin n))) (a b : Fin n) :
    gr (insert s(a, b) F) = gr F ⊔ SimpleGraph.edge a b := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Sym2.eq_iff]
  tauto

lemma not_isDiag_of_isForest {T : Finset (Sym2 (Fin n))}
    (hT : (DoublingMST.completeGraph n).IsForest T) {e : Sym2 (Fin n)} (he : e ∈ T) :
    ¬ e.IsDiag := by
  intro hdiag
  induction e with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    apply hT
    refine ⟨a, Graph.Walk.cons s(a, a) rfl (Graph.Walk.nil a), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [Graph.Walk.edges]
      · simp [Graph.Walk.support]
      · simp [Graph.Walk.edges]
    · intro e he
      simp [Graph.Walk.edges] at he
      rw [he]; exact he ▸ ‹s(a, a) ∈ T›

lemma isAcyclic_of_isForest {F : Finset (Sym2 (Fin n))}
    (hF : (DoublingMST.completeGraph n).IsForest F) : (gr F).IsAcyclic := by
  intro v c hc
  apply hF
  refine ⟨v, ofWalk c, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ofWalk_edges]; exact hc.edges_nodup
  · rw [ofWalk_support]; exact hc.nodup_dropLast_support
  · rw [ofWalk_edges, SimpleGraph.Walk.length_edges]
    have := hc.three_le_length
    omega
  · intro e he
    rw [ofWalk_edges] at he
    exact mem_of_mem_edgeSet (c.edges_subset_edgeSet he)

lemma isForest_of_isAcyclic {F : Finset (Sym2 (Fin n))} (hdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hac : (gr F).IsAcyclic) : (DoublingMST.completeGraph n).IsForest F := by
  rintro ⟨v, p, hcirc, hsub⟩
  have hp : ∀ e ∈ p.edges, e ∈ (gr F).edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hsub e he, hdiag e (hsub e he)⟩
  obtain ⟨q, hqe, hqs⟩ : ∃ q : (gr F).Walk v v, q.edges = p.edges ∧ q.support = p.support :=
    ⟨toWalk _ p hp, toWalk_edges _ p hp, toWalk_support _ p hp⟩
  apply hac q
  rw [SimpleGraph.Walk.isCycle_def]
  obtain ⟨hnd, hdl, hlen⟩ := hcirc
  have hlen' : 1 ≤ q.length := by rw [← SimpleGraph.Walk.length_edges, hqe]; exact hlen
  have hne : q ≠ SimpleGraph.Walk.nil := by
    intro h
    rw [h] at hlen'
    simp at hlen'
  refine ⟨?_, hne, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hqe]; exact hnd
  · have hsupp : q.support = v :: q.support.tail := (q.cons_tail_support).symm
    have htne : q.support.tail ≠ [] := by
      intro h
      have hl := q.length_support
      rw [hsupp, h] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    have hgl : ∀ (L : List (Fin n)) (hL : L ≠ []) (ht : L.tail ≠ []),
        L.getLast hL = L.tail.getLast ht := by
      intro L hL ht
      cases L with
      | nil => exact absurd rfl hL
      | cons a t => exact List.getLast_cons ht
    apply tail_nodup_of_dropLast_nodup v q.support.tail htne
    · rw [← hgl q.support (by simp) htne]
      exact q.getLast_support
    · rw [← hsupp, hqs]; exact hdl

lemma not_reach_erase {F : Finset (Sym2 (Fin n))}
    (hF : (DoublingMST.completeGraph n).IsForest F) {a b : Fin n} (he : s(a, b) ∈ F) :
    ¬ (gr (F.erase s(a, b))).Reachable a b := by
  have hac := isAcyclic_of_isForest hF
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hF he (by simp [h])
  have hadj : (gr F).Adj a b := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hab⟩
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hac hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  have : gr (F.erase s(a, b)) = (gr F).deleteEdges {s(a, b)} := by
    ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj, Finset.coe_erase,
      Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    tauto
  rw [this]; exact hbr

lemma reach_split {F1 F2 : Finset (Sym2 (Fin n))} {a b : Fin n}
    (hsub : ∀ e ∈ F2, e ∈ F1 ∨ e = s(a, b)) {x t : Fin n} (h : (gr F2).Reachable x t) :
    (gr F1).Reachable x t ∨ ((gr F1).Reachable x a ∧ (gr F1).Reachable b t) ∨
      ((gr F1).Reachable x b ∧ (gr F1).Reachable a t) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x y t hxy p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hsub _ hxy.1 with h1 | h1
    · have hr : (gr F1).Reachable x y :=
        SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h1, hxy.2⟩)
      rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (hr.trans h)
      · exact Or.inr (Or.inl ⟨hr.trans h2, h3⟩)
      · exact Or.inr (Or.inr ⟨hr.trans h2, h3⟩)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl (h2.symm.trans h3)
        · exact Or.inl h3
      · rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl h3
        · exact Or.inl (h2.symm.trans h3)

section Roots
variable {R : Finset (Fin n)} {F : Finset (Sym2 (Fin n))}

lemma exists_root (hF : IsRootedSpanningForest R F) (v : Fin n) :
    ∃ r ∈ R, (gr F).Reachable v r := by
  obtain ⟨r, ⟨hr, h⟩, _⟩ := hF.2 v
  exact ⟨r, hr, reachIn_iff.mp h⟩

lemma root_unique (hF : IsRootedSpanningForest R F) {v r1 r2 : Fin n} (h1 : r1 ∈ R)
    (h1' : (gr F).Reachable v r1) (h2 : r2 ∈ R) (h2' : (gr F).Reachable v r2) : r1 = r2 :=
  (hF.2 v).unique ⟨h1, reachIn_iff.mpr h1'⟩ ⟨h2, reachIn_iff.mpr h2'⟩

lemma split_erase (a b : Fin n) : ∀ e ∈ F, e ∈ F.erase s(a, b) ∨ e = s(a, b) := by
  intro e he
  by_cases h : e = s(a, b)
  · exact Or.inr h
  · exact Or.inl (Finset.mem_erase.mpr ⟨h, he⟩)

lemma rootless_or (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F) :
    (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable a r) ∨
      (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable b r) := by
  by_contra h
  push Not at h
  obtain ⟨⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩ := h
  have hsub := gr_mono (Finset.erase_subset s(a, b) F)
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hF.1 he (by simp [h])
  have hadj : (gr F).Reachable a b :=
    SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hab⟩)
  have : r1 = r2 := root_unique hF hr1 (h1.mono hsub) hr2 (hadj.trans (h2.mono hsub))
  subst this
  exact not_reach_erase hF.1 he (h1.trans h2.symm)

lemma rootless_conn (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F)
    {v w : Fin n} (hv : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable v r)
    (hw : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable w r) :
    (gr (F.erase s(a, b))).Reachable v w := by
  have key : ∀ x, (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable x r) →
      ((gr (F.erase s(a, b))).Reachable x a ∧ ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable b r) ∨
      ((gr (F.erase s(a, b))).Reachable x b ∧ ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable a r) := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := exists_root hF x
    rcases reach_split (split_erase a b) hxr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h (hx r hr)
    · exact Or.inl ⟨h1, r, hr, h2⟩
    · exact Or.inr ⟨h1, r, hr, h2⟩
  have hboth : ¬ ((∃ r ∈ R, (gr (F.erase s(a, b))).Reachable b r) ∧
      ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable a r) := by
    rintro ⟨⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩
    rcases rootless_or hF he with h | h
    · exact h r2 hr2 h2
    · exact h r1 hr1 h1
  rcases key v hv with ⟨hva, hb⟩ | ⟨hvb, ha⟩ <;>
    rcases key w hw with ⟨hwa, hb'⟩ | ⟨hwb, ha'⟩
  · exact hva.trans hwa.symm
  · exact absurd ⟨hb, ha'⟩ hboth
  · exact absurd ⟨hb', ha⟩ hboth
  · exact hvb.trans hwb.symm

lemma exchange (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F)
    {w y : Fin n} (hw : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable w r)
    (hwy : ¬ (gr (F.erase s(a, b))).Reachable w y) :
    IsRootedSpanningForest R (insert s(w, y) (F.erase s(a, b))) := by
  set H := gr (F.erase s(a, b)) with hH
  have hHF : H ≤ gr F := gr_mono (Finset.erase_subset _ _)
  have hHF' : H ≤ gr (insert s(w, y) (F.erase s(a, b))) := gr_mono (Finset.subset_insert _ _)
  have hwy' : w ≠ y := fun h => hwy (h ▸ SimpleGraph.Reachable.refl _)
  have hadj : (gr (insert s(w, y) (F.erase s(a, b)))).Adj w y := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp, hwy'⟩

  have hy : ∃ r ∈ R, H.Reachable y r := by
    by_contra h
    push Not at h
    exact hwy (rootless_conn hF he hw h)
  obtain ⟨ry, hry, hyr⟩ := hy
  refine ⟨?_, fun v => ?_⟩
  · apply isForest_of_isAcyclic
    · intro e' he'
      rcases Finset.mem_insert.mp he' with h | h
      · rw [h, Sym2.mk_isDiag_iff]; exact hwy'
      · exact not_isDiag_of_isForest hF.1 (Finset.mem_of_mem_erase h)
    · rw [gr_insert]
      exact ((isAcyclic_of_isForest hF.1).anti hHF).sup_edge_of_not_reachable hwy
  · set F' := insert s(w, y) (F.erase s(a, b)) with hF'
    have hsplit : ∀ r ∈ R, reachIn F' v r →
        H.Reachable v r ∨ (H.Reachable v w ∧ H.Reachable y r) := by
      intro r hr h
      have hsub : ∀ e ∈ F', e ∈ F.erase s(a, b) ∨ e = s(w, y) := by
        intro e he'
        rcases Finset.mem_insert.mp he' with h | h
        · exact Or.inr h
        · exact Or.inl h
      rcases reach_split hsub (reachIn_iff.mp h) with h | h | ⟨_, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h2 (hw r hr)
    have huniq : ∀ r1 r2, r1 ∈ R → reachIn F' v r1 → r2 ∈ R → reachIn F' v r2 → r1 = r2 := by
      intro r1 r2 hr1 h1 hr2 h2
      rcases hsplit r1 hr1 h1 with h1 | ⟨h1w, h1y⟩ <;>
        rcases hsplit r2 hr2 h2 with h2 | ⟨h2w, h2y⟩
      · exact root_unique hF hr1 (h1.mono hHF) hr2 (h2.mono hHF)
      · exact absurd (h2w.symm.trans h1) (hw r1 hr1)
      · exact absurd (h1w.symm.trans h2) (hw r2 hr2)
      · exact root_unique hF hr1 (h1y.mono hHF) hr2 (h2y.mono hHF)
    have hex : ∃ r, r ∈ R ∧ reachIn F' v r := by
      obtain ⟨rv, hrv, hvr⟩ := exists_root hF v
      by_cases hH' : H.Reachable v rv
      · exact ⟨rv, hrv, reachIn_iff.mpr (hH'.mono hHF')⟩
      · have hvroot : ∀ r ∈ R, ¬ H.Reachable v r := by
          intro r hr hvr'
          have := root_unique hF hr (hvr'.mono hHF) hrv hvr
          subst this; exact hH' hvr'
        exact ⟨ry, hry, reachIn_iff.mpr (((rootless_conn hF he hvroot hw).mono hHF').trans
          (hadj.reachable.trans (hyr.mono hHF')))⟩
    obtain ⟨r, hr, hvr⟩ := hex
    exact ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', h'⟩ => huniq _ _ hr' h' hr hvr⟩

end Roots

lemma merge {Q : Finset (Fin n)} {F : Finset (Sym2 (Fin n))} (hF : IsRootedSpanningForest Q F)
    {v r0 : Fin n} (hv : v ∈ Q) (hr : r0 ∈ Q) (hne : v ≠ r0) :
    IsRootedSpanningForest (Q.erase v) (insert s(r0, v) F) := by
  have hsub : F ⊆ insert s(r0, v) F := Finset.subset_insert _ _
  have hnr : ¬ (gr F).Reachable r0 v := fun h =>
    hne (root_unique hF hr (SimpleGraph.Reachable.refl _) hv h).symm
  have hadj : (gr (insert s(r0, v) F)).Adj v r0 := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp [Sym2.eq_swap], hne⟩
  refine ⟨?_, fun x => ?_⟩
  · apply isForest_of_isAcyclic
    · intro e he
      rcases Finset.mem_insert.mp he with h | h
      · rw [h, Sym2.mk_isDiag_iff]; exact fun h' => hne h'.symm
      · exact not_isDiag_of_isForest hF.1 h
    · rw [gr_insert]
      exact (isAcyclic_of_isForest hF.1).sup_edge_of_not_reachable hnr
  · have hsplit : ∀ t ∈ Q.erase v, reachIn (insert s(r0, v) F) x t →
        (gr F).Reachable x t ∨ ((gr F).Reachable x v ∧ t = r0) := by
      intro t ht h
      have hsub' : ∀ e ∈ insert s(r0, v) F, e ∈ F ∨ e = s(r0, v) := by
        intro e he
        rcases Finset.mem_insert.mp he with h | h
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨htv, htQ⟩ := Finset.mem_erase.mp ht
      rcases reach_split hsub' (reachIn_iff.mp h) with h | ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact absurd (root_unique hF hv (SimpleGraph.Reachable.refl _) htQ h2).symm htv
      · exact Or.inr ⟨h1, (root_unique hF hr (SimpleGraph.Reachable.refl _) htQ h2).symm⟩
    have huniq : ∀ t1 t2, t1 ∈ Q.erase v → reachIn (insert s(r0, v) F) x t1 →
        t2 ∈ Q.erase v → reachIn (insert s(r0, v) F) x t2 → t1 = t2 := by
      intro t1 t2 ht1 h1 ht2 h2
      have ht1' := Finset.mem_erase.mp ht1
      have ht2' := Finset.mem_erase.mp ht2
      rcases hsplit t1 ht1 h1 with g1 | ⟨g1v, e1⟩ <;>
        rcases hsplit t2 ht2 h2 with g2 | ⟨g2v, e2⟩
      · exact root_unique hF ht1'.2 g1 ht2'.2 g2
      · exact absurd (root_unique hF ht1'.2 g1 hv g2v) ht1'.1
      · exact absurd (root_unique hF ht2'.2 g2 hv g1v) ht2'.1
      · rw [e1, e2]
    have hex : ∃ t, t ∈ Q.erase v ∧ reachIn (insert s(r0, v) F) x t := by
      obtain ⟨t, ht, hxt⟩ := exists_root hF x
      by_cases htv : t = v
      · subst htv
        exact ⟨r0, Finset.mem_erase.mpr ⟨hne.symm, hr⟩,
          reachIn_iff.mpr ((hxt.mono (gr_mono hsub)).trans hadj.reachable)⟩
      · exact ⟨t, Finset.mem_erase.mpr ⟨htv, ht⟩, reachIn_iff.mpr (hxt.mono (gr_mono hsub))⟩
    obtain ⟨t, ht, hxt⟩ := hex
    exact ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', h'⟩ => huniq _ _ ht' h' ht hxt⟩

lemma isRootedSpanningForest_empty : IsRootedSpanningForest (univ : Finset (Fin n)) ∅ := by
  refine ⟨?_, fun v => ⟨v, ⟨mem_univ _, reachIn_iff.mpr (SimpleGraph.Reachable.refl _)⟩, ?_⟩⟩
  · rintro ⟨v, p, ⟨_, _, hlen⟩, hsub⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hlen
    simpa using hsub e he
  · rintro r ⟨_, h⟩
    rw [reachIn_iff, gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
      SimpleGraph.reachable_bot] at h
    exact h.symm

lemma exists_rootedSpanningForest {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∃ F, IsRootedSpanningForest R F := by
  classical
  obtain ⟨r0, hr0⟩ := hR
  have key : ∀ S : Finset (Fin n), S ⊆ Rᶜ → ∃ F, IsRootedSpanningForest Sᶜ F := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simpa using isRootedSpanningForest_empty⟩
    | @insert v S hvS ih =>
      intro hsub
      obtain ⟨F, hF⟩ := ih (subset_trans (subset_insert _ _) hsub)
      have hvR : v ∉ R := by simpa using hsub (mem_insert_self v S)
      have hr0S : r0 ∈ Sᶜ := by
        rw [mem_compl]; intro h
        exact (mem_compl.mp (hsub (mem_insert_of_mem h))) hr0
      have hne : v ≠ r0 := fun h => hvR (h ▸ hr0)
      have := merge hF (v := v) (r0 := r0) (by simpa using hvS) hr0S hne
      rw [show Sᶜ.erase v = (insert v S)ᶜ by ext x; simp] at this
      exact ⟨_, this⟩
  simpa using key Rᶜ subset_rfl

theorem exists_rootedMSF (d : Fin n → Fin n → ℝ) {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∃ F, IsRootedMSF d R F := by
  classical
  set S := (univ : Finset (Finset (Sym2 (Fin n)))).filter (fun F => IsRootedSpanningForest R F)
  obtain ⟨F0, hF0⟩ := exists_rootedSpanningForest hR
  obtain ⟨F, hF, hmin⟩ :=
    Finset.exists_min_image S (DoublingMST.treeWeight d) ⟨F0, by simp [S, hF0]⟩
  exact ⟨F, by simpa [S] using hF, fun F' hF' => hmin F' (by simp [S, hF'])⟩

end MTSPPK

end ASM30


section ASM31
-- from Solutions.PW.Gen

namespace MTSPPW
open Finset CombOpt.SpanningTree MetricTSPSublinear MTSPPK

variable {n : ℕ}

noncomputable def key (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ ×ₗ ℕ :=
  toLex (DoublingMST.edgeCost d e, c e)

section
variable {c : Sym2 (Fin n) → ℕ}

lemma key_injective (hc : Function.Injective c) (d : Fin n → Fin n → ℝ) :
    Function.Injective (key c d) := by
  intro a b h
  have := congrArg (fun p => (ofLex p).2) h
  exact hc this

lemma key_lt_of_le_of_ne (hc : Function.Injective c) {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)}
    (h : key c d e ≤ key c d f) (hne : e ≠ f) : key c d e < key c d f :=
  lt_of_le_of_ne h (fun h' => hne (key_injective hc d h'))

lemma edgeCost_le_of_key_lt {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)}
    (h : key c d e < key c d f) : DoublingMST.edgeCost d e ≤ DoublingMST.edgeCost d f := by
  unfold key at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le
end

noncomputable def below (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  by classical exact univ.filter fun f => key c d f < key c d e

lemma mem_below {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)} :
    f ∈ below c d e ↔ key c d f < key c d e := by
  unfold below; simp

def conn (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  (gr (S ∪ R.sym2)).Reachable x y

def rooted (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x : Fin n) : Prop :=
  ∃ r ∈ R, (gr S).Reachable x r

lemma conn_symm {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : conn R S x y) : conn R S y x := SimpleGraph.Reachable.symm h

lemma conn_mono {R : Finset (Fin n)} {S T : Finset (Sym2 (Fin n))} (hST : S ⊆ T) {x y : Fin n}
    (h : conn R S x y) : conn R T x y :=
  h.mono (gr_mono (Finset.union_subset_union hST subset_rfl))

lemma conn_of_mem {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : s(x, y) ∈ S) : conn R S x y := by
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp [h], hxy⟩)

lemma conn_of_mem_R {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (hx : x ∈ R) (hy : y ∈ R) : conn R S x y := by
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hxy⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sym2_iff]
      right; intro a ha
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption)

lemma conn_split {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : conn R S x y) : (gr S).Reachable x y ∨ (rooted R S x ∧ rooted R S y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x z y hxz p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hxz
    obtain ⟨hmem, hne⟩ := hxz
    rw [Finset.coe_union, Set.mem_union] at hmem
    rcases hmem with hS | hR
    · have hr : (gr S).Reachable x z :=
        SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hS, hne⟩)
      rcases ih with h | ⟨⟨r, hr', h1⟩, h2⟩
      · exact Or.inl (hr.trans h)
      · exact Or.inr ⟨⟨r, hr', hr.trans h1⟩, h2⟩
    · rw [Finset.mem_coe, Finset.mem_sym2_iff] at hR
      have hx : x ∈ R := hR x (Sym2.mem_mk_left _ _)
      have hz : z ∈ R := hR z (Sym2.mem_mk_right _ _)
      refine Or.inr ⟨⟨x, hx, SimpleGraph.Reachable.refl _⟩, ?_⟩
      rcases ih with h | ⟨_, h2⟩
      · exact ⟨z, hz, h.symm⟩
      · exact h2

lemma conn_of_reach {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : (gr S).Reachable x y) : conn R S x y :=
  h.mono (gr_mono Finset.subset_union_left)

lemma conn_of_rooted {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (hx : rooted R S x) (hy : rooted R S y) : conn R S x y := by
  obtain ⟨r1, hr1, h1⟩ := hx
  obtain ⟨r2, hr2, h2⟩ := hy
  exact ((conn_of_reach h1).trans (conn_of_mem_R hr1 hr2)).trans (conn_of_reach h2.symm)

lemma reach_of_adj_reach {G H : SimpleGraph (Fin n)} (hGH : ∀ u v, G.Adj u v → H.Reachable u v)
    {x y : Fin n} (h : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hGH _ _ hadj).trans ih

noncomputable def kruskalRooted (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  by classical exact
    univ.filter fun e => ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b

section Kruskal
variable {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {R : Finset (Fin n)}

lemma mem_kruskalRooted {e : Sym2 (Fin n)} :
    e ∈ kruskalRooted c d R ↔ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b := by
  unfold kruskalRooted; simp

lemma not_conn_of_mem {a b : Fin n} (h : s(a, b) ∈ kruskalRooted c d R) :
    a ≠ b ∧ ¬ conn R (below c d s(a, b)) a b := by
  rw [mem_kruskalRooted] at h
  exact ⟨fun hab => h.1 (by simp [hab]), h.2 a b rfl⟩

lemma conn_of_not_mem {a b : Fin n} (hab : a ≠ b) (h : s(a, b) ∉ kruskalRooted c d R) :
    conn R (below c d s(a, b)) a b := by
  rw [mem_kruskalRooted] at h
  push Not at h
  obtain ⟨a', b', he, hc⟩ := h (by simpa using hab)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc
  · exact conn_symm hc

lemma below_ssubset {e f : Sym2 (Fin n)} (h : key c d f < key c d e) : below c d f ⊂ below c d e := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨f, mem_below.mpr h, fun h' => lt_irrefl _ (mem_below.mp h')⟩
  · intro g hg; exact mem_below.mpr ((mem_below.mp hg).trans h)

theorem conn_below_inter (e : Sym2 (Fin n)) {x y : Fin n} (h : conn R (below c d e) x y) :
    conn R (kruskalRooted c d R ∩ below c d e) x y := by
  induction hc : (below c d e).card using Nat.strong_induction_on generalizing e x y with
  | _ m ih =>
  subst hc
  refine reach_of_adj_reach (fun u v huv => ?_) h
  rw [SimpleGraph.fromEdgeSet_adj, Finset.coe_union, Set.mem_union] at huv
  obtain ⟨hmem, hne⟩ := huv
  rcases hmem with hb | hR
  · rw [Finset.mem_coe] at hb
    by_cases hK : s(u, v) ∈ kruskalRooted c d R
    · exact conn_of_mem (Finset.mem_inter.mpr ⟨hK, hb⟩)
    · have hlt := mem_below.mp hb
      have h1 := ih _ (Finset.card_lt_card (below_ssubset hlt)) s(u, v) (conn_of_not_mem hne hK) rfl
      exact conn_mono (Finset.inter_subset_inter subset_rfl (below_ssubset hlt).subset) h1
  · rw [Finset.mem_coe, Finset.mem_sym2_iff] at hR
    exact conn_of_mem_R (hR u (Sym2.mem_mk_left _ _)) (hR v (Sym2.mem_mk_right _ _))

lemma invariant (hc : Function.Injective c) (S : Finset (Sym2 (Fin n))) (hS : S ⊆ kruskalRooted c d R) :
    (gr S).IsAcyclic ∧ ∀ r1 ∈ R, ∀ r2 ∈ R, (gr S).Reachable r1 r2 → r1 = r2 := by
  classical
  induction S using Finset.induction_on_max_value (key c d) with
  | empty =>
    refine ⟨?_, fun r1 _ r2 _ h => ?_⟩
    · simp only [gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty]
      exact SimpleGraph.isAcyclic_bot
    · simp only [gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
        SimpleGraph.reachable_bot] at h
      exact h
  | insert e S heS hmax ih =>
    obtain ⟨hac, hroot⟩ := ih (subset_trans (Finset.subset_insert _ _) hS)
    have heK := hS (Finset.mem_insert_self e S)
    induction e with
    | _ a b =>
    obtain ⟨hab, hnc⟩ := not_conn_of_mem heK
    have hSb : S ⊆ below c d s(a, b) := fun x hx =>
      mem_below.mpr (key_lt_of_le_of_ne hc (hmax x hx) (fun h => heS (h ▸ hx)))
    have hnc' : ¬ conn R S a b := fun h => hnc (conn_mono hSb h)
    have hnr : ¬ (gr S).Reachable a b := fun h => hnc' (conn_of_reach h)
    have hsub : ∀ f ∈ insert s(a, b) S, f ∈ S ∨ f = s(a, b) := by
      intro f hf
      rcases Finset.mem_insert.mp hf with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine ⟨?_, fun r1 hr1 r2 hr2 h => ?_⟩
    · rw [gr_insert]; exact hac.sup_edge_of_not_reachable hnr
    · rcases reach_split hsub h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hroot r1 hr1 r2 hr2 h
      · exact absurd (conn_of_rooted ⟨r1, hr1, h1.symm⟩ ⟨r2, hr2, h2⟩) hnc'
      · exact absurd (conn_of_rooted ⟨r2, hr2, h2⟩ ⟨r1, hr1, h1.symm⟩) hnc'

theorem kruskal_isRootedSpanningForest (hc : Function.Injective c) (hR : R.Nonempty) :
    IsRootedSpanningForest R (kruskalRooted c d R) := by
  obtain ⟨hac, hroot⟩ := invariant (d := d) (R := R) hc _ subset_rfl
  refine ⟨isForest_of_isAcyclic (fun e he => (mem_kruskalRooted.mp he).1) hac, fun v => ?_⟩
  obtain ⟨r0, hr0⟩ := hR
  have hex : rooted R (kruskalRooted c d R) v := by
    by_cases hv : v = r0
    · exact ⟨r0, hr0, hv ▸ SimpleGraph.Reachable.refl _⟩
    · by_cases hK : s(v, r0) ∈ kruskalRooted c d R
      · exact ⟨r0, hr0, SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hK, hv⟩)⟩
      · have h := conn_mono Finset.inter_subset_left
          (conn_below_inter _ (conn_of_not_mem hv hK))
        rcases conn_split h with h | ⟨h, _⟩
        · exact ⟨r0, hr0, h⟩
        · exact h
  obtain ⟨r, hr, hvr⟩ := hex
  refine ⟨r, ⟨hr, reachIn_iff.mpr hvr⟩, fun r' ⟨hr', h'⟩ => ?_⟩
  exact hroot r' hr' r hr ((reachIn_iff.mp h').symm.trans hvr)

lemma eq_of_subset {F1 F2 : Finset (Sym2 (Fin n))} (h1 : IsRootedSpanningForest R F1)
    (h2 : IsRootedSpanningForest R F2) (hsub : F1 ⊆ F2) : F1 = F2 := by
  refine Finset.Subset.antisymm hsub fun e he => ?_
  by_contra heF
  induction e with
  | _ a b =>
  have hs : F1 ⊆ F2.erase s(a, b) := fun f hf =>
    Finset.mem_erase.mpr ⟨fun h => heF (h ▸ hf), hsub hf⟩
  rcases rootless_or h2 he with h | h
  · obtain ⟨r, hr, har⟩ := exists_root h1 a
    exact h r hr (har.mono (gr_mono hs))
  · obtain ⟨r, hr, hbr⟩ := exists_root h1 b
    exact h r hr (hbr.mono (gr_mono hs))

lemma exchange_step {M : Finset (Sym2 (Fin n))} (hM : IsRootedMSF d R M) {a b : Fin n}
    (hf : s(a, b) ∈ M) (hfK : s(a, b) ∉ kruskalRooted c d R)
    (ha : ∀ r ∈ R, ¬ (gr (M.erase s(a, b))).Reachable a r) :
    ∃ M', IsRootedMSF d R M' ∧ (M' \ kruskalRooted c d R).card < (M \ kruskalRooted c d R).card := by
  classical
  set K := kruskalRooted c d R
  set f := s(a, b) with hfdef
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hM.1.1 hf (by simp [f, h])
  have hb : ∃ r ∈ R, (gr (M.erase f)).Reachable b r := by
    by_contra hb
    push Not at hb
    exact not_reach_erase hM.1.1 hf (rootless_conn hM.1 hf ha hb)
  obtain ⟨p⟩ := conn_below_inter (d := d) (R := R) f (conn_of_not_mem hab hfK)
  obtain ⟨dt, -, hfst, hsnd⟩ := p.exists_boundary_dart
    {x | ∀ r ∈ R, ¬ (gr (M.erase f)).Reachable x r} ha (by simpa using hb)
  set w := dt.fst
  set y := dt.snd
  have hadj := dt.adj
  rw [SimpleGraph.fromEdgeSet_adj, Finset.coe_union, Set.mem_union] at hadj
  obtain ⟨hmem, hwy⟩ := hadj
  have hw : ∀ r ∈ R, ¬ (gr (M.erase f)).Reachable w r := hfst
  have hgK : s(w, y) ∈ K ∩ below c d f := by
    rcases hmem with h | h
    · exact h
    · rw [Finset.mem_coe, Finset.mem_sym2_iff] at h
      exact absurd (SimpleGraph.Reachable.refl _) (hw w (h w (Sym2.mem_mk_left _ _)))
  rw [Finset.mem_inter, mem_below] at hgK
  have hy : ∃ r ∈ R, (gr (M.erase f)).Reachable y r := by simpa using hsnd
  obtain ⟨ry, hry, hyr⟩ := hy
  have hnr : ¬ (gr (M.erase f)).Reachable w y := fun h => hw ry hry (h.trans hyr)
  have hF' := exchange hM.1 hf hw hnr
  have hnot : s(w, y) ∉ M.erase f := fun h => hnr (SimpleGraph.Adj.reachable (by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h, hwy⟩))
  have hcost := edgeCost_le_of_key_lt hgK.2
  have hwt : DoublingMST.treeWeight d (insert s(w, y) (M.erase f)) ≤
      DoublingMST.treeWeight d M := by
    unfold DoublingMST.treeWeight
    rw [Finset.sum_insert hnot, ← Finset.add_sum_erase M _ hf]
    linarith
  refine ⟨insert s(w, y) (M.erase f), ⟨hF', fun F' hF'' => hwt.trans (hM.2 F' hF'')⟩, ?_⟩
  have hsub : insert s(w, y) (M.erase f) \ K ⊆ (M \ K).erase f := by
    intro g hg
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hg ⊢
    rcases hg with ⟨h | ⟨h1, h2⟩, h3⟩
    · exact absurd (h ▸ hgK.1) h3
    · exact ⟨h1, h2, h3⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub)
    (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hf, hfK⟩))

theorem kruskal_isRootedMSF (hc : Function.Injective c) (hR : R.Nonempty) : IsRootedMSF d R (kruskalRooted c d R) := by
  classical
  have hK := kruskal_isRootedSpanningForest (d := d) hc hR
  suffices h : ∀ m, ∀ M, IsRootedMSF d R M → (M \ kruskalRooted c d R).card = m →
      ∃ M', IsRootedMSF d R M' ∧ M' ⊆ kruskalRooted c d R by
    obtain ⟨M0, hM0⟩ := exists_rootedMSF d hR
    obtain ⟨M, hM, hsub⟩ := h _ M0 hM0 rfl
    rw [← eq_of_subset hM.1 hK hsub]; exact hM
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M hM hm
  by_cases hsub : M ⊆ kruskalRooted c d R
  · exact ⟨M, hM, hsub⟩
  obtain ⟨f, hfM, hfK⟩ := Finset.not_subset.mp hsub
  induction f with
  | _ a b =>
  rcases rootless_or hM.1 hfM with h | h
  · obtain ⟨M', hM', hlt⟩ := exchange_step hM hfM hfK h
    exact ih _ (hm ▸ hlt) M' hM' rfl
  · rw [Sym2.eq_swap] at hfM hfK h
    obtain ⟨M', hM', hlt⟩ := exchange_step hM hfM hfK h
    exact ih _ (hm ▸ hlt) M' hM' rfl

end Kruskal

section Published
variable (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n)

lemma code_published_injective : Function.Injective (RootedKruskalE.code (n := n)) := by
  intro e f h
  induction e using Sym2.ind with | _ x y => ?_
  induction f using Sym2.ind with | _ z w => ?_
  simp only [RootedKruskalE.code, Sym2.lift_mk] at h
  have hn : 0 < n := x.pos
  have hdiv : ∀ p q : Fin n, (min (p : ℕ) q * n + max (p : ℕ) q) / n = min (p : ℕ) q ∧
      (min (p : ℕ) q * n + max (p : ℕ) q) % n = max (p : ℕ) q := by
    intro p q
    have hm : max (p : ℕ) q < n := max_lt p.2 q.2
    constructor
    · rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hm, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hmin : min (x : ℕ) y = min (z : ℕ) w := by rw [← (hdiv x y).1, ← (hdiv z w).1, h]
  have hmax : max (x : ℕ) y = max (z : ℕ) w := by rw [← (hdiv x y).2, ← (hdiv z w).2, h]
  rcases le_total (x : ℕ) y with h1 | h1 <;> rcases le_total (z : ℕ) w with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_right h1, max_eq_right h1, max_eq_left h1, min_eq_left h2,
      min_eq_right h2, max_eq_right h2, max_eq_left h2] at hmin hmax <;>
    (rw [Fin.ext hmin, Fin.ext hmax]; try exact Sym2.eq_swap)

lemma below_published (e : Sym2 (Fin n)) : RootedKruskalE.below d e = below RootedKruskalE.code d e := by
  ext f
  unfold RootedKruskalE.below below
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem kruskalRooted_published :
    RootedKruskalE.kruskalRooted d R = kruskalRooted RootedKruskalE.code d R := by
  ext e
  simp only [RootedKruskalE.kruskalRooted, kruskalRooted, Finset.mem_filter, Finset.mem_univ,
    true_and, below_published]
  rfl

end Published

end MTSPPW

end ASM31


section ASM32
-- from Solutions.S9v2.G_Easy

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section G
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma G_d_nonneg (hd : DoublingMST.IsMetric d) (x y : Fin n) : 0 ≤ d x y := by
  have h1 := hd.2.2 x y x
  have h2 := (hd.1 x x).2 rfl
  rw [hd.2.1 y x] at h1; linarith

lemma G_edgeCost_nonneg (hd : DoublingMST.IsMetric d) (e : Sym2 (Fin n)) :
    0 ≤ DoublingMST.edgeCost d e := by
  induction e using Sym2.ind with
  | h x y =>
    simp only [DoublingMST.edgeCost, Sym2.lift_mk]
    exact le_min (G_d_nonneg hd x y) (G_d_nonneg hd y x)

theorem cutLP_nonneg_pf (hd : DoublingMST.IsMetric d) (S : Finset (Fin n)) : 0 ≤ cutLP d S := by
  unfold cutLP
  apply Real.sInf_nonneg
  rintro t ⟨x, hx, rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (G_edgeCost_nonneg hd e) (hx.1 e)

lemma G_exists_spanningTree :
    ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, fun u => Fin.elim0 u, MTSPPK.isRootedSpanningForest_empty.1⟩
  · obtain ⟨F, hF⟩ := MTSPPK.exists_rootedSpanningForest (R := {(⟨0, hn⟩ : Fin n)}) (singleton_nonempty _)
    refine ⟨F, fun u v => ?_, hF.1⟩
    obtain ⟨ru, ⟨hru, hu⟩, -⟩ := hF.2 u
    obtain ⟨rv, ⟨hrv, hv⟩, -⟩ := hF.2 v
    rw [mem_singleton] at hru hrv; subst hru; subst hrv
    exact MTSPPK.reachIn_iff.mpr ((MTSPPK.reachIn_iff.mp hu).trans (MTSPPK.reachIn_iff.mp hv).symm)

lemma G_cutLP_le_tree (hd : DoublingMST.IsMetric d) {T : Finset (Sym2 (Fin n))}
    (hT : (DoublingMST.completeGraph n).IsSpanningTree T) : cutLP d univ ≤ DoublingMST.treeWeight d T := by
  let x : Sym2 (Fin n) → ℝ := fun e => if e ∈ T then 1 else 0
  have hfeas : IsCutFeasible (univ : Finset (Fin n)) x := by
    refine ⟨fun e => by simp only [x]; split_ifs <;> norm_num, fun A _ hA hAu => ?_⟩
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
      by_contra h; simp only [not_exists, not_not] at h; exact hAu (eq_univ_iff_forall.mpr h)
    obtain ⟨p⟩ := MTSPPK.reachIn_iff.mp (hT.1 u v)
    obtain ⟨dt, hdt, ha, hb⟩ := p.exists_boundary_dart (A : Set (Fin n)) (by simpa using hu) (by simpa using hv)
    have hedge : s(dt.fst, dt.snd) ∈ T := by
      have := dt.adj
      rw [SimpleGraph.fromEdgeSet_adj] at this
      exact this.1
    have hmem : s(dt.fst, dt.snd) ∈ cutEdges univ A :=
      mem_image.mpr ⟨(dt.fst, dt.snd), mem_product.mpr ⟨by simpa using ha, by simpa using hb⟩, rfl⟩
    calc (1 : ℝ) = x s(dt.fst, dt.snd) := by simp [x, hedge]
      _ ≤ ∑ e ∈ cutEdges univ A, x e :=
          single_le_sum (f := x) (fun e _ => by simp only [x]; split_ifs <;> norm_num) hmem
  have hle : cutLP d univ ≤ ∑ e ∈ pairsIn univ, DoublingMST.edgeCost d e * x e := by
    unfold cutLP
    refine csInf_le ⟨0, ?_⟩ ⟨x, hfeas, rfl⟩
    rintro t ⟨y, hy, rfl⟩
    exact sum_nonneg fun e _ => mul_nonneg (G_edgeCost_nonneg hd e) (hy.1 e)
  refine hle.trans ?_
  · simp only [x, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.mp he).2)
      (fun e _ _ => G_edgeCost_nonneg hd e)

theorem K_le_M_pf (hd : DoublingMST.IsMetric d) : cutLP d univ ≤ DoublingMST.mstWeight d := by
  obtain ⟨T, hT⟩ := G_exists_spanningTree (n := n)
  unfold DoublingMST.mstWeight
  refine le_csInf ⟨_, T, hT, rfl⟩ ?_
  rintro w ⟨T', hT', rfl⟩
  exact G_cutLP_le_tree hd hT'

theorem mst_nonneg_pf (hd : DoublingMST.IsMetric d) : 0 ≤ DoublingMST.mstWeight d := by
  unfold DoublingMST.mstWeight
  apply Real.sInf_nonneg
  rintro w ⟨T, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => G_edgeCost_nonneg hd e

lemma G_reach {R : Finset (Fin n)} (hR : R.Nonempty) (v : Fin n) :
    ∃ r ∈ R, (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Reachable v r := by
  obtain ⟨r, ⟨hr, hreach⟩, -⟩ :=
    (MTSPPW.kruskal_isRootedSpanningForest (d := d) MTSPPW.code_published_injective hR).2 v
  rw [← MTSPPW.kruskalRooted_published] at hreach
  exact ⟨r, hr, MTSPPK.reachIn_iff.mp hreach⟩

lemma G_rdepth_mem {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v : Fin n}
    (h : ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) :
    ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = rdepth F R v := by
  obtain ⟨r, hr, ⟨p⟩⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = k})
    ⟨_, r, hr, p, rfl⟩

lemma G_rdepth_le {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v r : Fin n} (hr : r ∈ R)
    (p : (RootedKruskalE.gr F).Walk v r) : rdepth F R v ≤ p.length :=
  Nat.sInf_le ⟨r, hr, p, rfl⟩

lemma G_rdepth_step (F : Finset (Sym2 (Fin n))) (R : Finset (Fin n))
    (hreach : ∀ v, ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) (v : Fin n) (hv : v ∉ R) :
    ∃ u, s(v, u) ∈ F ∧ rdepth F R u + 1 = rdepth F R v := by
  obtain ⟨r, hr, p, hp⟩ := G_rdepth_mem (hreach v)
  cases p with
  | nil => exact absurd hr hv
  | @cons _ u _ hadj q =>
    refine ⟨u, ?_, ?_⟩
    · rw [RootedKruskalE.gr, SimpleGraph.fromEdgeSet_adj] at hadj; exact hadj.1
    · have h1 := G_rdepth_le hr q
      obtain ⟨r', hr', p', hp'⟩ := G_rdepth_mem (hreach u)
      have h2 := G_rdepth_le hr' (Walk.cons hadj p')
      simp only [Walk.length_cons] at hp h2
      omega

theorem parR_spec_pf (R : Finset (Fin n)) (hR : R.Nonempty) :
    (∀ r ∈ R, parR d R r = r) ∧
    (∀ v, v ∉ R → s(v, parR d R v) ∈ RootedKruskalE.kruskalRooted d R ∧
      rdepth (RootedKruskalE.kruskalRooted d R) R (parR d R v) <
        rdepth (RootedKruskalE.kruskalRooted d R) R v) := by
  refine ⟨fun r hr => by simp [parR, fpar, hr], fun v hv => ?_⟩
  have hex := G_rdepth_step _ R (G_reach (d := d) hR) v hv
  have hp : parR d R v = hex.choose := by
    simp only [parR, fpar, if_neg hv]; rw [dif_pos hex]
  rw [hp]
  have := hex.choose_spec
  exact ⟨this.1, by omega⟩

theorem ftree_spec_pf (R : Finset (Fin n)) (z : Fin n) (hz : z ∈ R) :
    (ftree R (parR d R) z).root = z ∧ (∀ v, v ∉ R → (ftree R (parR d R) z).par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → (ftree R (parR d R) z).par r = z) := by
  have hR : R.Nonempty := ⟨z, hz⟩
  have hspec := parR_spec_pf (d := d) R hR
  let par' : Fin n → Fin n := fun v => if v ∈ R then z else parR d R v
  have hreach : ∀ v, ∃ j, par'^[j] v = z := by
    intro v
    induction hk : rdepth (RootedKruskalE.kruskalRooted d R) R v using Nat.strong_induction_on
      generalizing v with
    | _ k ih =>
      by_cases hvR : v ∈ R
      · by_cases hvz : v = z
        · exact ⟨0, hvz⟩
        · exact ⟨1, by simp [par', hvR]⟩
      · obtain ⟨-, hlt⟩ := hspec.2 v hvR
        obtain ⟨j, hj⟩ := ih _ (hk ▸ hlt) (parR d R v) rfl
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [par', hvR] using hj⟩
  let T : MTSP814E.RTree (Fin n) := ⟨par', z, by simp [par', hz], hreach⟩
  have hex : ∃ T : MTSP814E.RTree (Fin n), T.root = z ∧ (∀ v, v ∉ R → T.par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → T.par r = z) :=
    ⟨T, rfl, fun v hv => by simp [T, par', hv], fun r hr _ => by simp [T, par', hr]⟩
  unfold ftree
  rw [dif_pos hex]
  exact hex.choose_spec

lemma G_sigma_eq {P : Par} {Mhat : ℝ} {ωb : ΩB P n} {St : Stage n}
    (hSt : outcome P d Mhat ωb = .run St) : St.σ = P.ε * Mhat / (100 * n) := by
  simp only [outcome] at hSt
  split_ifs at hSt with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at hSt
  cases l with
  | early w => cases hSt
  | fail => cases hSt
  | fin S N k => cases hSt; rfl

theorem tau_nonneg_pf {P : Par} (hε : 0 ≤ P.ε) (im : Impl P d) {Mhat : ℝ} (hM : 0 ≤ Mhat)
    (ωb : ΩB P n) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    0 ≤ im.tau St ωc := by
  have hσ : 0 ≤ St.σ := by
    rw [G_sigma_eq hSt]; exact div_nonneg (mul_nonneg hε hM) (by positivity)
  unfold Impl.tau ACells.tauTot
  refine Finset.sum_nonneg fun Q _ => ?_
  unfold ACells.tauP MTSP811E.tau
  refine mul_nonneg hσ (Real.sInf_nonneg ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun s _ => (hy.1 s).1

theorem tau_nonneg_pf' {c : ℝ} {P : Par} (hP : P.Ok c) (im : Impl P d) {Mhat : ℝ} (hM : 0 ≤ Mhat)
    (ωb : ΩB P n) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    0 ≤ im.tau St ωc :=
  tau_nonneg_pf hP.hε.le im hM ωb St hSt ωc

end G

end MTSPS9E

end ASM32


section ASM33
-- from Solutions.S9v2.G_Outcome

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section G4
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma G_loop_ne_fail {P : Par} {Mhat : ℝ} :
    ∀ (f : ℕ) (S : Finset (Fin n)) (k : ℕ),
      (1 + P.ε) / 2 * Mhat < cutLP d S + f * (P.ε * Mhat) → loop P d Mhat (f + 1) S k ≠ .fail := by
  intro f
  induction f with
  | zero =>
    intro S k h
    rw [loop, if_pos (by simpa using h)]; simp
  | succ f ih =>
    intro S k h
    rw [loop]
    split_ifs with h1 h2
    · simp
    · exact ih _ _ (by push_cast at h; linarith)
    · simp

lemma G_fuel {c : ℝ} {P : Par} (hP : P.Ok c) : P.fuel = (⌈1 / P.ε⌉₊ + 1) + 1 := by
  obtain ⟨a, -, -, hPa⟩ := hP.hstd
  rw [hPa]; rfl

theorem outcome_ne_fail_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hMpos : 0 < Mhat) (hn2 : 2 ≤ n) (ωb : ΩB P n) (hb : BaseGood P d ωb) :
    outcome P d Mhat ωb ≠ .fail := by
  have hR := hb.1
  have hε := hP.hε
  simp only [outcome]
  rw [dif_pos ⟨hR, hn2⟩]
  have hl : loop P d Mhat P.fuel (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n) 0 ≠ .fail := by
    rw [G_fuel hP]
    apply G_loop_ne_fail
    have h0 := cutLP_nonneg_pf hd (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n)
    have h1 : 1 / P.ε ≤ (⌈1 / P.ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ (⌈1 / P.ε⌉₊ : ℝ) * P.ε := by
      have := mul_le_mul_of_nonneg_right h1 hε.le
      rwa [div_mul_cancel₀ (1 : ℝ) hε.ne'] at this
    push_cast
    nlinarith
  generalize loop P d Mhat P.fuel (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n) 0 = l at hl ⊢
  cases l with
  | early v => simp
  | fail => exact absurd rfl hl
  | fin S N k => simp

lemma G_cutLP_pos (hd : DoublingMST.IsMetric d) (hn : 2 ≤ n) : 0 < cutLP d univ := by
  set a : Fin n := ⟨0, by omega⟩
  have hne : (univ.erase a).Nonempty := ⟨⟨1, by omega⟩, by simp [a, Fin.ext_iff]⟩
  set c0 := (univ.erase a).inf' hne (fun b => d a b)
  have hc0 : 0 < c0 := by
    rw [Finset.lt_inf'_iff]; intro b hb
    have hba : b ≠ a := (mem_erase.mp hb).1
    rcases (G_d_nonneg hd a b).lt_or_eq with h | h
    · exact h
    · exact absurd ((hd.1 a b).1 h.symm).symm hba
  have hfeas : IsCutFeasible (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) := by
    refine ⟨fun _ => zero_le_one, fun A _ hA hAu => ?_⟩
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
      by_contra h; simp only [not_exists, not_not] at h; exact hAu (eq_univ_iff_forall.mpr h)
    have hmem : s(u, v) ∈ cutEdges univ A :=
      mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, by simp [hv]⟩, rfl⟩
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_pos.mpr ⟨_, hmem⟩
  refine lt_of_lt_of_le hc0 (le_csInf ⟨_, _, hfeas, rfl⟩ ?_)
  rintro t ⟨x, hx, rfl⟩
  have hcut := hx.2 {a} (subset_univ _) (singleton_nonempty a) (by
    intro h
    have : (⟨1, by omega⟩ : Fin n) ∈ ({a} : Finset (Fin n)) := h ▸ mem_univ _
    simp [a, Fin.ext_iff] at this)
  have hcost : ∀ e ∈ cutEdges univ {a}, c0 ≤ DoublingMST.edgeCost d e ∧ e ∈ pairsIn univ := by
    intro e he
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := mem_image.mp he
    simp only [mem_product, mem_singleton, mem_sdiff, mem_univ, true_and] at hp
    obtain ⟨h1, hp2⟩ := hp
    subst h1
    refine ⟨?_, ?_⟩
    · simp only [DoublingMST.edgeCost, Sym2.lift_mk]
      rw [hd.2.1 p2 a, min_self]
      exact Finset.inf'_le (fun b => d a b) (mem_erase.mpr ⟨hp2, mem_univ _⟩)
    · simp only [pairsIn, mem_filter, Finset.mk_mem_sym2_iff, mem_univ, true_and,
        Sym2.mk_isDiag_iff]
      exact Ne.symm hp2
  calc c0 ≤ c0 * ∑ e ∈ cutEdges univ {a}, x e := le_mul_of_one_le_right hc0.le hcut
    _ = ∑ e ∈ cutEdges univ {a}, c0 * x e := mul_sum _ _ _
    _ ≤ ∑ e ∈ cutEdges univ {a}, DoublingMST.edgeCost d e * x e :=
        sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hcost e he).1 (hx.1 e)
    _ ≤ ∑ e ∈ pairsIn univ, DoublingMST.edgeCost d e * x e :=
        sum_le_sum_of_subset_of_nonneg (fun e he => (hcost e he).2)
          (fun e _ _ => mul_nonneg (G_edgeCost_nonneg hd e) (hx.1 e))

lemma G_amax_le_one (ε : ℝ) : amax ε ≤ 1 := by
  unfold amax
  have : (1 : ℝ) ≤ 10 ^ 6 * 10 ^ (⌈1 / ε⌉₊ + 2) := by
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := ⌈1 / ε⌉₊ + 2); nlinarith
  rw [div_le_one (by positivity)]; exact this

lemma G_n0_ge_two {c : ℝ} {P : Par} (hP : P.Ok c) : 2 ≤ P.n0 := by
  obtain ⟨a, ha, haM, hPa⟩ := hP.hstd
  have hn0 : P.n0 = ⌈(1 / (P.ε * a)) ^ (1000 / a)⌉₊ := by rw [hPa]; rfl
  have hε := hP.hε; have hε7 := hP.hε7
  have ha1 := (haM.trans (G_amax_le_one P.ε))
  have hεa : P.ε * a < 1 := by
    have : P.ε < 1 := lt_of_le_of_lt hε7 (by norm_num)
    nlinarith
  have hb : 1 < 1 / (P.ε * a) := one_lt_one_div (mul_pos hε ha) hεa
  have h1 : (1 : ℝ) < (1 / (P.ε * a)) ^ (1000 / a) := Real.one_lt_rpow hb (by positivity)
  rw [hn0]
  exact Nat.lt_ceil.mpr (by exact_mod_cast h1)

theorem outcome_ne_fail_pf' {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (ωb : ΩB P n) (hb : BaseGood P d ωb) :
    outcome P d Mhat ωb ≠ .fail :=
  outcome_ne_fail_pf hP hd
    (lt_of_lt_of_le (lt_of_lt_of_le (G_cutLP_pos hd (le_trans (G_n0_ge_two hP) hn)) (K_le_M_pf hd)) hM)
    (le_trans (G_n0_ge_two hP) hn) ωb hb

end G4

end MTSPS9E

end ASM33


section ASM34
-- from Solutions.S9v2.I_Forest

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IForest
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma I_d_nonneg (hd : DoublingMST.IsMetric d) (x y : Fin n) : 0 ≤ d x y := by
  have h1 := hd.2.2 x y x
  have h2 := (hd.1 x x).2 rfl
  rw [hd.2.1 y x] at h1; linarith

lemma I_edgeCost_nonneg (hd : DoublingMST.IsMetric d) (e : Sym2 (Fin n)) :
    0 ≤ DoublingMST.edgeCost d e := by
  induction e using Sym2.ind with
  | h x y =>
    simp only [DoublingMST.edgeCost, Sym2.lift_mk]
    exact le_min (I_d_nonneg hd x y) (I_d_nonneg hd y x)

lemma I_edgeCost_mk (hd : DoublingMST.IsMetric d) (x y : Fin n) :
    DoublingMST.edgeCost d s(x, y) = d x y := by
  simp only [DoublingMST.edgeCost, Sym2.lift_mk, hd.2.1 y x, min_self]

theorem I_mst_nonneg (hd : DoublingMST.IsMetric d) : 0 ≤ DoublingMST.mstWeight d := by
  unfold DoublingMST.mstWeight
  apply Real.sInf_nonneg
  rintro w ⟨T, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => I_edgeCost_nonneg hd e

lemma I_reach {R : Finset (Fin n)} (hR : R.Nonempty) (v : Fin n) :
    ∃ r ∈ R, (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Reachable v r := by
  obtain ⟨r, ⟨hr, hreach⟩, -⟩ :=
    (MTSPPW.kruskal_isRootedSpanningForest (d := d) MTSPPW.code_published_injective hR).2 v
  rw [← MTSPPW.kruskalRooted_published] at hreach
  exact ⟨r, hr, MTSPPK.reachIn_iff.mp hreach⟩

lemma I_rdepth_mem {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v : Fin n}
    (h : ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) :
    ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = rdepth F R v := by
  obtain ⟨r, hr, ⟨p⟩⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = k})
    ⟨_, r, hr, p, rfl⟩

lemma I_rdepth_le {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v r : Fin n} (hr : r ∈ R)
    (p : (RootedKruskalE.gr F).Walk v r) : rdepth F R v ≤ p.length :=
  Nat.sInf_le ⟨r, hr, p, rfl⟩

lemma I_rdepth_step (F : Finset (Sym2 (Fin n))) (R : Finset (Fin n))
    (hreach : ∀ v, ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) (v : Fin n) (hv : v ∉ R) :
    ∃ u, s(v, u) ∈ F ∧ rdepth F R u + 1 = rdepth F R v := by
  obtain ⟨r, hr, p, hp⟩ := I_rdepth_mem (hreach v)
  cases p with
  | nil => exact absurd hr hv
  | @cons _ u _ hadj q =>
    refine ⟨u, ?_, ?_⟩
    · rw [RootedKruskalE.gr, SimpleGraph.fromEdgeSet_adj] at hadj; exact hadj.1
    · have h1 := I_rdepth_le hr q
      obtain ⟨r', hr', p', hp'⟩ := I_rdepth_mem (hreach u)
      have h2 := I_rdepth_le hr' (Walk.cons hadj p')
      simp only [Walk.length_cons] at hp h2
      omega

theorem I_parR_spec (R : Finset (Fin n)) (hR : R.Nonempty) :
    (∀ r ∈ R, parR d R r = r) ∧
    (∀ v, v ∉ R → s(v, parR d R v) ∈ RootedKruskalE.kruskalRooted d R ∧
      rdepth (RootedKruskalE.kruskalRooted d R) R (parR d R v) <
        rdepth (RootedKruskalE.kruskalRooted d R) R v) := by
  refine ⟨fun r hr => by simp [parR, fpar, hr], fun v hv => ?_⟩
  have hex := I_rdepth_step _ R (I_reach (d := d) hR) v hv
  have hp : parR d R v = hex.choose := by
    simp only [parR, fpar, if_neg hv]; rw [dif_pos hex]
  rw [hp]
  have := hex.choose_spec
  exact ⟨this.1, by omega⟩

theorem I_ftree_spec (R : Finset (Fin n)) (z : Fin n) (hz : z ∈ R) :
    (ftree R (parR d R) z).root = z ∧ (∀ v, v ∉ R → (ftree R (parR d R) z).par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → (ftree R (parR d R) z).par r = z) := by
  have hR : R.Nonempty := ⟨z, hz⟩
  have hspec := I_parR_spec (d := d) R hR
  let par' : Fin n → Fin n := fun v => if v ∈ R then z else parR d R v
  have hreach : ∀ v, ∃ j, par'^[j] v = z := by
    intro v
    induction hk : rdepth (RootedKruskalE.kruskalRooted d R) R v using Nat.strong_induction_on
      generalizing v with
    | _ k ih =>
      by_cases hvR : v ∈ R
      · by_cases hvz : v = z
        · exact ⟨0, hvz⟩
        · exact ⟨1, by simp [par', hvR]⟩
      · obtain ⟨-, hlt⟩ := hspec.2 v hvR
        obtain ⟨j, hj⟩ := ih _ (hk ▸ hlt) (parR d R v) rfl
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [par', hvR] using hj⟩
  let T : MTSP814E.RTree (Fin n) := ⟨par', z, by simp [par', hz], hreach⟩
  have hex : ∃ T : MTSP814E.RTree (Fin n), T.root = z ∧ (∀ v, v ∉ R → T.par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → T.par r = z) :=
    ⟨T, rfl, fun v hv => by simp [T, par', hv], fun r hr _ => by simp [T, par', hr]⟩
  unfold ftree
  rw [dif_pos hex]
  exact hex.choose_spec

lemma I_reach_of_edges {F E0 : Finset (Sym2 (Fin n))} :
    ∀ {y r : Fin n} (P : (fromEdgeSet (F : Set (Sym2 (Fin n)))).Walk y r),
      (∀ g ∈ P.edges, g ∈ E0) → (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable y r := by
  intro y r P
  induction P with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c h p ih =>
    intro hE
    have hab : (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Adj a b := by
      rw [fromEdgeSet_adj] at h ⊢
      exact ⟨hE _ (by simp), h.2⟩
    exact hab.reachable.trans (ih fun g hg => hE g (by simp [hg]))

lemma I_trail_split {F E0 : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)} :
    ∀ {y r : Fin n} (P : (fromEdgeSet (F : Set (Sym2 (Fin n)))).Walk y r), P.IsTrail → f ∈ P.edges →
      (∀ g ∈ P.edges, g ≠ f → g ∈ E0) →
      ∃ a b, f = s(a, b) ∧ (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable y a ∧
        (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable b r := by
  intro y r P
  induction P with
  | nil => intro _ hf; simp at hf
  | @cons a b c h p ih =>
    intro hT hf hE
    rw [Walk.isTrail_cons] at hT
    by_cases hab : s(a, b) = f
    · refine ⟨a, b, hab.symm, Reachable.refl _, I_reach_of_edges p fun g hg => hE g (by simp [hg]) ?_⟩
      rintro rfl; exact hT.2 (hab ▸ hg)
    · have hf' : f ∈ p.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hf
        rcases hf with hf | hf
        · exact absurd hf.symm hab
        · exact hf
      obtain ⟨x, z, hxz, h1, h2⟩ := ih hT.1 hf' fun g hg hgf => hE g (by simp [hg]) hgf
      have hadj : (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Adj a b := by
        rw [fromEdgeSet_adj] at h ⊢
        exact ⟨hE _ (by simp) hab, h.2⟩
      exact ⟨x, z, hxz, hadj.reachable.trans h1, h2⟩

lemma I_trail_bound (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} {v r x : Fin n}
    (P : (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Walk v r) (hP : P.IsTrail)
    (hr : r ∈ R) (hx : x ∈ R) :
    ∀ f ∈ P.edges, DoublingMST.edgeCost d f ≤ d v x := by
  set c := RootedKruskalE.code (n := n)
  have hc : Function.Injective c := MTSPPW.code_published_injective
  intro f0 hf0
  by_contra hlt
  push Not at hlt
  have hne : P.edges.toFinset.Nonempty := ⟨f0, List.mem_toFinset.mpr hf0⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image P.edges.toFinset (MTSPPW.key c d) hne
  rw [List.mem_toFinset] at hf
  have hvx_lt : MTSPPW.key c d s(v, x) < MTSPPW.key c d f := by
    have h1 : MTSPPW.key c d f0 ≤ MTSPPW.key c d f := hmax f0 (List.mem_toFinset.mpr hf0)
    have h2 : MTSPPW.key c d s(v, x) < MTSPPW.key c d f0 := by
      unfold MTSPPW.key
      rw [Prod.Lex.toLex_lt_toLex]
      left
      rw [I_edgeCost_mk hd]; exact hlt
    exact h2.trans_le h1
  have hFmem : f ∈ MTSPPW.kruskalRooted c d R := by
    rw [← MTSPPW.kruskalRooted_published]
    have := P.edges_subset_edgeSet hf
    rw [RootedKruskalE.gr, edgeSet_fromEdgeSet] at this
    exact this.1
  obtain ⟨a, b, hfab, h1, h2⟩ := I_trail_split (E0 := MTSPPW.below c d f) P hP hf
    (fun g hg hgf => MTSPPW.mem_below.mpr
      (MTSPPW.key_lt_of_le_of_ne hc (hmax g (List.mem_toFinset.mpr hg)) hgf))
  rw [hfab] at hFmem
  apply (MTSPPW.not_conn_of_mem hFmem).2
  rw [← hfab]
  have hS : ∀ {p q : Fin n}, (fromEdgeSet ((MTSPPW.below c d f : Finset _) : Set (Sym2 (Fin n)))).Reachable p q →
      MTSPPW.conn R (MTSPPW.below c d f) p q := fun h =>
    h.mono (MTSPPK.gr_mono Finset.subset_union_left)
  have hvx : MTSPPW.conn R (MTSPPW.below c d f) v x :=
    MTSPPW.conn_of_mem (MTSPPW.mem_below.mpr hvx_lt)
  have hxr : MTSPPW.conn R (MTSPPW.below c d f) x r := MTSPPW.conn_of_mem_R hx hr
  exact (MTSPPW.conn_symm (hS h1)).trans (hvx.trans (hxr.trans (MTSPPW.conn_symm (hS h2))))

theorem I_parR_le (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) {v x : Fin n}
    (hv : v ∉ R) (hx : x ∈ R) : d v (parR d R v) ≤ d v x := by
  obtain ⟨hmem, hlt⟩ := (I_parR_spec (d := d) R hR).2 v hv
  set u := parR d R v
  have hvu : v ≠ u := by rintro h; rw [← h] at hlt; exact lt_irrefl _ hlt
  have hadj : (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Adj v u := by
    rw [RootedKruskalE.gr, fromEdgeSet_adj]; exact ⟨hmem, hvu⟩
  obtain ⟨r, hr, W, hW⟩ := I_rdepth_mem (I_reach (d := d) hR u)
  have hvW : v ∉ W.bypass.support := by
    intro hvs
    have h1 := I_rdepth_le (F := RootedKruskalE.kruskalRooted d R) hr (W.bypass.dropUntil v hvs)
    have h2 := W.bypass.length_dropUntil_le_length hvs
    have h3 := W.length_bypass_le_length
    omega
  have hpath : (Walk.cons hadj W.bypass).IsPath := W.bypass_isPath.cons hvW
  have := I_trail_bound hd (Walk.cons hadj W.bypass) hpath.isTrail hr hx
    s(v, u) (by simp)
  rwa [I_edgeCost_mk hd] at this

theorem I_parR_le_dS (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) {v : Fin n}
    (hv : v ∉ R) : d v (parR d R v) ≤ dS d R v := by
  unfold dS; rw [dif_pos hR]
  exact Finset.le_inf' _ _ fun x hx => I_parR_le hd hR hv hx

lemma I_split {Q : Finset (Fin n)} {F : Finset (Sym2 (Fin n))} (hF : IsRootedSpanningForest Q F)
    {v : Fin n} (hv : v ∉ Q) : ∃ F' ⊆ F, IsRootedSpanningForest (insert v Q) F' := by
  obtain ⟨r, hr, hvr⟩ := MTSPPK.exists_root hF v
  obtain ⟨W⟩ := hvr
  set P := W.bypass
  have hP : P.IsPath := W.bypass_isPath
  cases hPc : P with
  | nil => exact absurd hr hv
  | @cons _ w _ hadj P' =>
    have hT : (Walk.cons hadj P').IsTrail := hPc ▸ hP.isTrail
    rw [Walk.isTrail_cons] at hT
    have he : s(v, w) ∈ F := by
      rw [MTSPPK.gr, fromEdgeSet_adj] at hadj; exact hadj.1
    refine ⟨F.erase s(v, w), Finset.erase_subset _ _, ?_, fun x => ?_⟩
    · rintro ⟨y, p, hc, hsub⟩
      exact hF.1 ⟨y, p, hc, fun e he' => Finset.mem_of_mem_erase (hsub e he')⟩
    have hsub' := MTSPPK.split_erase (F := F) v w
    have hnvw := MTSPPK.not_reach_erase hF.1 he
    have hwr : (MTSPPK.gr (F.erase s(v, w))).Reachable w r := by
      refine I_reach_of_edges (F := F) P' fun g hg => Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact hT.2 hg
      · have := P'.edges_subset_edgeSet hg
        rw [edgeSet_fromEdgeSet] at this; exact this.1
    have hFsub : F.erase s(v, w) ⊆ F := Finset.erase_subset _ _

    have hvnot : ∀ t ∈ Q, ¬ (MTSPPK.gr (F.erase s(v, w))).Reachable v t := by
      intro t ht h
      have : t = r := MTSPPK.root_unique hF ht (h.mono (MTSPPK.gr_mono hFsub)) hr
        (Walk.reachable W)
      exact hnvw (h.trans (this ▸ hwr.symm))
    have hroot : ∃ t, t ∈ insert v Q ∧ reachIn (F.erase s(v, w)) x t := by
      obtain ⟨t, ht, hxt⟩ := MTSPPK.exists_root hF x
      rcases MTSPPK.reach_split hsub' hxt with h | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨t, Finset.mem_insert_of_mem ht, MTSPPK.reachIn_iff.mpr h⟩
      · exact ⟨v, Finset.mem_insert_self _ _, MTSPPK.reachIn_iff.mpr h1⟩
      · exact absurd h2 (hvnot t ht)
    obtain ⟨t, ht, hxt⟩ := hroot
    refine ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', hxt'⟩ => ?_⟩
    rw [MTSPPK.reachIn_iff] at hxt hxt'
    have key : ∀ s1 s2, s1 ∈ insert v Q → s2 ∈ insert v Q →
        (MTSPPK.gr (F.erase s(v, w))).Reachable x s1 → (MTSPPK.gr (F.erase s(v, w))).Reachable x s2 →
        s1 = v → s2 = v := by
      intro s1 s2 _ hs2 h1 h2 hs1
      subst hs1
      rcases Finset.mem_insert.mp hs2 with h | h
      · exact h
      · exact absurd (h1.symm.trans h2) (hvnot s2 h)
    rcases Finset.mem_insert.mp ht with h | h
    · exact (key t t' ht ht' hxt hxt' h).trans h.symm
    · rcases Finset.mem_insert.mp ht' with h' | h'
      · exact h'.trans (key t' t ht' ht hxt' hxt h').symm
      · exact MTSPPK.root_unique hF h' (hxt'.mono (MTSPPK.gr_mono hFsub)) h
          (hxt.mono (MTSPPK.gr_mono hFsub))

lemma I_rooted_sub {T : Finset (Sym2 (Fin n))} {z : Fin n} (hT : IsRootedSpanningForest {z} T) :
    ∀ S : Finset (Fin n), ∃ F' ⊆ T, IsRootedSpanningForest (insert z S) F' := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨T, subset_rfl, by simpa using hT⟩
  | @insert v S _ ih =>
    obtain ⟨F, hFT, hF⟩ := ih
    by_cases hv : v ∈ insert z S
    · refine ⟨F, hFT, ?_⟩
      rw [Finset.insert_comm, Finset.insert_eq_of_mem hv]; exact hF
    · obtain ⟨F', hF'F, hF'⟩ := I_split hF hv
      refine ⟨F', hF'F.trans hFT, ?_⟩
      rw [Finset.insert_comm]; exact hF'

lemma I_spanning_rooted {T : Finset (Sym2 (Fin n))}
    (hT : (DoublingMST.completeGraph n).IsSpanningTree T) (z : Fin n) :
    IsRootedSpanningForest {z} T :=
  ⟨hT.2, fun v => ⟨z, ⟨Finset.mem_singleton_self _, hT.1 v z⟩, fun r ⟨hr, _⟩ =>
    Finset.mem_singleton.mp hr⟩⟩

lemma I_KR_published_MSF {R : Finset (Fin n)} (hR : R.Nonempty) :
    IsRootedMSF d R (RootedKruskalE.kruskalRooted d R) := by
  rw [MTSPPW.kruskalRooted_published]
  exact MTSPPW.kruskal_isRootedMSF MTSPPW.code_published_injective hR

theorem I_KR_le_mst (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) :
    DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R) ≤ DoublingMST.mstWeight d := by
  obtain ⟨z, hz⟩ := hR
  unfold DoublingMST.mstWeight
  apply le_csInf
  ·
    have hK := (I_KR_published_MSF (d := d) (R := {z}) (Finset.singleton_nonempty z)).1
    refine ⟨_, RootedKruskalE.kruskalRooted d {z}, ⟨fun u v => ?_, hK.1⟩, rfl⟩
    obtain ⟨r1, ⟨hr1, hu⟩, -⟩ := hK.2 u
    obtain ⟨r2, ⟨hr2, hv⟩, -⟩ := hK.2 v
    rw [Finset.mem_singleton] at hr1 hr2
    subst hr1 hr2
    have := (MTSPPK.reachIn_iff.mp hu).trans (MTSPPK.reachIn_iff.mp hv).symm
    exact MTSPPK.reachIn_iff.mpr this
  · rintro w ⟨T, hT, rfl⟩
    obtain ⟨F', hF'T, hF'⟩ := I_rooted_sub (I_spanning_rooted hT z) (R.erase z)
    rw [Finset.insert_erase hz] at hF'
    calc DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R)
        ≤ DoublingMST.treeWeight d F' := (I_KR_published_MSF ⟨z, hz⟩).2 F' hF'
      _ ≤ DoublingMST.treeWeight d T :=
        Finset.sum_le_sum_of_subset_of_nonneg hF'T fun e _ _ => I_edgeCost_nonneg hd e

theorem I_sum_parR_le_mst (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∑ v ∈ univ.filter (fun v => v ∉ R), d v (parR d R v) ≤ DoublingMST.mstWeight d := by
  have hspec := (I_parR_spec (d := d) R hR).2
  have hinj : Set.InjOn (fun v => s(v, parR d R v)) ((univ.filter (fun v => v ∉ R) : Finset (Fin n)) :
      Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    rcases Sym2.eq_iff.mp huv with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · have a := (hspec u hu).2
      have b := (hspec v hv).2
      rw [h2] at a; rw [← h1] at b
      exact absurd (b.trans a) (lt_irrefl _)
  calc ∑ v ∈ univ.filter (fun v => v ∉ R), d v (parR d R v)
      = ∑ v ∈ univ.filter (fun v => v ∉ R), DoublingMST.edgeCost d s(v, parR d R v) := by
        refine Finset.sum_congr rfl fun v _ => (I_edgeCost_mk hd _ _).symm
    _ = ∑ e ∈ (univ.filter (fun v => v ∉ R)).image (fun v => s(v, parR d R v)),
          DoublingMST.edgeCost d e := (Finset.sum_image hinj).symm
    _ ≤ DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => I_edgeCost_nonneg hd e
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        exact (hspec v (Finset.mem_filter.mp hv).2).1
    _ ≤ _ := I_KR_le_mst hd hR

end IForest

end MTSPS9E

end ASM34


section ASM35
-- from Solutions.SMP.Cheb

set_option linter.unusedSimpArgs false

open scoped Classical

namespace MTSPSMP
open Finset

noncomputable def tmean {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, X x) / K

noncomputable def tvar {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, (X x - tmean X) ^ 2) / K

lemma sum_pi_prod {r K : ℕ} (h : Fin r → Fin K → ℝ) :
    ∑ u : Fin r → Fin K, ∏ k, h k (u k) = ∏ k, ∑ x, h k x := (Fintype.prod_sum h).symm

lemma sum_coord {r K : ℕ} (h : Fin K → ℝ) (i : Fin r) :
    ∑ u : Fin r → Fin K, h (u i) = (K : ℝ) ^ (r - 1) * ∑ x, h x := by
  have e : ∀ u : Fin r → Fin K, h (u i) = ∏ k, (if k = i then h (u k) else 1) := by
    intro u; rw [prod_ite_eq' univ i]; simp
  simp_rw [e]
  rw [sum_pi_prod (fun k x => if k = i then h x else 1)]
  have : ∀ k, (∑ x : Fin K, if k = i then h x else 1) = if k = i then ∑ x, h x else (K : ℝ) := by
    intro k; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite, filter_eq' univ i, prod_const, prod_const]
  simp only [mem_univ, if_true, card_singleton, pow_one]
  have hc : (univ.filter (fun x : Fin r => ¬x = i)).card = r - 1 := by
    rw [filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hc, mul_comm]

lemma cross_zero {r K : ℕ} (Y : Fin K → ℝ) (hY : ∑ x, Y x = 0) (i j : Fin r) (hij : i ≠ j) :
    ∑ u : Fin r → Fin K, Y (u i) * Y (u j) = 0 := by
  have e : ∀ u : Fin r → Fin K, Y (u i) * Y (u j) =
      ∏ k, ((if k = i then Y (u k) else 1) * (if k = j then Y (u k) else 1)) := by
    intro u
    rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_pi_prod (fun k x => (if k = i then Y x else 1) * (if k = j then Y x else 1))]
  apply prod_eq_zero (mem_univ i)
  simp [hij, hY]

lemma second_moment {r K : ℕ} (Y : Fin K → ℝ) (hY : ∑ x, Y x = 0) :
    ∑ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 = r * ((K : ℝ) ^ (r - 1) * ∑ x, Y x ^ 2) := by
  have e : ∀ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 = ∑ i, ∑ j, Y (u i) * Y (u j) := by
    intro u; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [sum_comm]
  have h2 : ∀ i : Fin r, ∑ u : Fin r → Fin K, ∑ j, Y (u i) * Y (u j) =
      ∑ u : Fin r → Fin K, Y (u i) ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    rw [sum_eq_zero (fun j hj => cross_zero Y hY i j (ne_of_mem_erase hj).symm), add_zero]
    simp [sq]
  simp_rw [h2, sum_coord (fun x => Y x ^ 2)]
  simp

theorem cheb_mean (K r : ℕ) (hK : 0 < K) (hr : 0 < r) (X : Fin K → ℝ) (a : ℝ) (ha : 0 < a) :
    ((univ.filter (fun u : Fin r → Fin K =>
        a ≤ |(∑ i, X (u i)) / r - tmean X|)).card : ℝ) ≤ (K : ℝ) ^ r * tvar X / (r * a ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set μ := tmean X
  set Y : Fin K → ℝ := fun x => X x - μ with hYdef
  have hYsum : ∑ x, Y x = 0 := by
    simp only [hYdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ,
      tmean]
    field_simp; ring
  have hZ : ∀ u : Fin r → Fin K, (∑ i, X (u i)) / r - μ = (∑ i, Y (u i)) / r := by
    intro u
    simp only [hYdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsm := second_moment (r := r) Y hYsum
  set S := univ.filter (fun u : Fin r → Fin K => a ≤ |(∑ i, X (u i)) / r - μ|)
  have hmark : (S.card : ℝ) * (r * a) ^ 2 ≤ ∑ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 := by
    calc (S.card : ℝ) * (r * a) ^ 2 = ∑ _u ∈ S, (r * a) ^ 2 := by simp
      _ ≤ ∑ u ∈ S, (∑ i, Y (u i)) ^ 2 := by
          apply sum_le_sum
          intro u hu
          have hu' := (mem_filter.mp hu).2
          rw [hZ u, abs_div, abs_of_pos hr', le_div_iff₀ hr'] at hu'
          rw [← sq_abs (∑ i, Y (u i))]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hvar : (∑ x, Y x ^ 2) = K * tvar X := by
    simp only [tvar, hYdef, μ]; field_simp
  rw [hsm, hvar] at hmark
  have hKr : (K : ℝ) ^ (r - 1) * K = (K : ℝ) ^ r := by
    rw [← pow_succ]; congr 1; omega
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * (r * a ^ 2) = (S.card : ℝ) * (r * a) ^ 2 / r := by field_simp
    _ ≤ r * ((K : ℝ) ^ (r - 1) * (K * tvar X)) / r := by gcongr
    _ = (K : ℝ) ^ r * tvar X := by rw [← hKr]; field_simp

theorem tvar_le (K : ℕ) (hK : 0 < K) (X : Fin K → ℝ) (c : ℝ) (hX0 : ∀ x, 0 ≤ X x)
    (hXc : ∀ x, X x ≤ c) : tvar X ≤ c * tmean X - tmean X ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e : tvar X = (∑ x, X x ^ 2) / K - tmean X ^ 2 := by
    simp only [tvar, tmean]
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [e]
  have : (∑ x, X x ^ 2) ≤ c * ∑ x, X x := by
    rw [mul_sum]; exact sum_le_sum fun x _ => by nlinarith [hX0 x, hXc x]
  have h2 : (∑ x, X x ^ 2) / K ≤ c * tmean X := by
    rw [tmean, mul_div_assoc']; exact div_le_div_of_nonneg_right this hK'.le
  linarith

theorem tvar_le_mul_mean (K : ℕ) (hK : 0 < K) (X : Fin K → ℝ) (c : ℝ) (hX0 : ∀ x, 0 ≤ X x)
    (hXc : ∀ x, X x ≤ c) : tvar X ≤ c * tmean X := by
  have := tvar_le K hK X c hX0 hXc
  nlinarith [sq_nonneg (tmean X)]

end MTSPSMP

end ASM35


section ASM36
-- from Solutions.S9v2.I_Ahat

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IAhat
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma I_outcome_run {P : Par} {Mhat : ℝ} {ωb : ΩB P n} {St : Stage n}
    (hSt : outcome P d Mhat ωb = .run St) :
    St.Sroot = Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∧ St.Sroot.Nonempty ∧
      St.parR = parR d St.Sroot ∧ St.σ = P.ε * Mhat / (100 * n) ∧
      ∃ z ∈ St.Sroot, St.tree = ftree St.Sroot (parR d St.Sroot) z := by
  simp only [outcome] at hSt
  split_ifs at hSt with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at hSt
  cases l with
  | early w => cases hSt
  | fail => cases hSt
  | fin S N k => cases hSt; exact ⟨rfl, hR.1, rfl, rfl, _, Finset.min'_mem _ hR.1, rfl⟩

section Frag
variable {Co : ACore n} (Δ : ACells Co) (St : Stage n)

lemma I_eqv_Vo {x y : Fin n} (h : Relation.EqvGen (Δ.CFRel d St) x y) :
    x = y ∨ (x ∈ Δ.Vo d St ∧ y ∈ Δ.Vo d St) := by
  induction h with
  | rel a b hab => exact Or.inr ⟨hab.1, hab.2.1⟩
  | refl => exact Or.inl rfl
  | symm a b _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1)
    · exact Or.inr ⟨h1.1, h2.2⟩

lemma I_frag_eq (j : Δ.FIdx d St) : ∃ u ∈ Δ.Vo d St, j.1 = Δ.cfragOf d St u := by
  obtain ⟨u, hu, hj⟩ := Finset.mem_image.mp j.2
  exact ⟨u, hu, hj.symm⟩

lemma I_frag_Vo (j : Δ.FIdx d St) {v : Fin n} (hv : v ∈ j.1) : v ∈ Δ.Vo d St := by
  obtain ⟨u, hu, hj⟩ := I_frag_eq Δ St j
  rw [hj, ACells.cfragOf, Finset.mem_filter] at hv
  rcases I_eqv_Vo Δ St hv.2 with h | h
  · exact h ▸ hu
  · exact h.2

lemma I_frag_nonempty (j : Δ.FIdx d St) : j.1.Nonempty := by
  obtain ⟨u, _, hj⟩ := I_frag_eq Δ St j
  refine ⟨u, ?_⟩
  rw [hj, ACells.cfragOf, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩

lemma I_frag_notR (j : Δ.FIdx d St) {v : Fin n} (hv : v ∈ j.1) : v ∉ St.Sroot := by
  have h := (Finset.mem_filter.mp (I_frag_Vo Δ St j hv)).2.1
  intro hR
  exact h (by unfold Stage.Fsp MTSPFRE.Fsplit; exact Finset.mem_union_left _ hR)

lemma I_frag_unique {j1 j2 : Δ.FIdx d St} {v : Fin n} (h1 : v ∈ j1.1) (h2 : v ∈ j2.1) : j1 = j2 := by
  have key : ∀ j : Δ.FIdx d St, v ∈ j.1 → j.1 = Δ.cfragOf d St v := by
    intro j hj
    obtain ⟨u, _, hu⟩ := I_frag_eq Δ St j
    rw [hu, ACells.cfragOf, Finset.mem_filter] at hj
    rw [hu]
    ext w
    simp only [ACells.cfragOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hj.2) h,
      fun h => Relation.EqvGen.trans _ _ _ hj.2 h⟩
  exact Subtype.ext ((key j1 h1).trans (key j2 h2).symm)

lemma I_fcell_contracted (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (j : Δ.FIdx d St) : Δ.Contracted d St (Δ.fcell d St j) := by
  have hspec := (I_parR_spec (d := d) St.Sroot hR).2
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image j.1
    (rdepth (RootedKruskalE.kruskalRooted d St.Sroot) St.Sroot) (I_frag_nonempty Δ St j)
  have hex : ∃ v ∈ j.1, St.parR v ∉ j.1 := by
    refine ⟨v0, hv0, fun h => ?_⟩
    rw [hpar] at h
    have := hmin _ h
    have := (hspec v0 (I_frag_notR Δ St j hv0)).2
    omega
  have htop : St.ftop j.1 ∈ j.1 := by
    unfold Stage.ftop; rw [dif_pos hex]; exact hex.choose_spec.1
  exact (Finset.mem_filter.mp (I_frag_Vo Δ St j htop)).2.2.1

noncomputable def I_W (j : Δ.FIdx d St) : ℝ := ∑ u ∈ j.1, d u (St.parR u)

lemma I_W_pos (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (j : Δ.FIdx d St) : 0 < I_W Δ St j := by
  obtain ⟨v, hv⟩ := I_frag_nonempty Δ St j
  have hv' : d v (St.parR v) ≠ 0 := by
    rw [Ne, hd.1, hpar]
    intro h
    have := ((I_parR_spec (d := d) St.Sroot hR).2 v (I_frag_notR Δ St j hv)).2
    rw [← h] at this; exact lt_irrefl _ this
  unfold I_W
  exact lt_of_lt_of_le (lt_of_le_of_ne (I_d_nonneg hd _ _) (Ne.symm hv'))
    (Finset.single_le_sum (fun u _ => I_d_nonneg hd u _) hv)

lemma I_disc_term {σ t : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    0 ≤ σ * (⌊t / σ⌋₊ : ℝ) ∧ σ * (⌊t / σ⌋₊ : ℝ) ≤ t := by
  refine ⟨mul_nonneg hσ (Nat.cast_nonneg _), ?_⟩
  rcases hσ.lt_or_eq with hσ | hσ
  · calc σ * (⌊t / σ⌋₊ : ℝ) ≤ σ * (t / σ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg ht hσ.le)) hσ.le
      _ = t := by field_simp
  · rw [← hσ]; simp [ht]

lemma I_aF_bounds (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (hroot : St.tree.root ∈ St.Sroot) (htree : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v)
    (hσ : 0 ≤ St.σ) (j : Δ.FIdx d St) {lam r : ℝ} {t : Fin n → ℝ}
    (hadm : MTSP811E.AdmissibleR St.tree d (Δ.FF d St j) (Δ.Fo d St j) lam r t) :
    0 ≤ St.aF t ∧ St.aF t ≤ I_W Δ St j := by
  have hzero : ∀ x, x ∉ j.1 → t x = 0 := by
    intro x hx
    apply hadm.1 x
    intro h
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact hne h'
    · exact hx h'
  have hin : ∀ x, x ∈ j.1 → 0 ≤ t x ∧ t x ≤ d x (St.parR x) := by
    intro x hx
    have hxR := I_frag_notR Δ St j hx
    have hxr : x ≠ St.tree.root := fun h => hxR (h ▸ hroot)
    have := hadm.2.1 x hxr
    rw [htree x hxR] at this
    exact this
  have ht0 : ∀ x, 0 ≤ t x := by
    intro x
    by_cases hx : x ∈ j.1
    · exact (hin x hx).1
    · rw [hzero x hx]
  unfold Stage.aF MTSP811E.discretize
  refine ⟨Finset.sum_nonneg fun x _ => (I_disc_term (ht0 x) hσ).1, ?_⟩
  calc ∑ x, St.σ * (⌊t x / St.σ⌋₊ : ℝ) ≤ ∑ x, (if x ∈ j.1 then d x (St.parR x) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := (I_disc_term (ht0 x) hσ).2
        split_ifs with hx
        · exact h.trans (hin x hx).2
        · rw [hzero x hx] at h ⊢; simpa using h
    _ = I_W Δ St j := by
        rw [← Finset.sum_filter]; unfold I_W; congr 1; ext x; simp

variable {Ω' : Type*}

lemma I_fA_sum (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty)
    (hpar : St.parR = parR d St.Sroot) (t : Δ.FIdx d St → Fin n → ℝ) :
    ∑ v, Δ.fA d St t v = Δ.Atot d St t := by
  have hW := I_W_pos Δ St hd hR hpar
  unfold ACells.fA ACells.Atot ACells.AP
  rw [Finset.sum_fiberwise_of_maps_to (g := Δ.fcell d St) (t := univ.filter (fun P => Δ.Contracted d St P))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, I_fcell_contracted Δ St hR hpar j⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have hfil : univ.filter (fun v => v ∈ j.1) = j.1 := by ext; simp
  rw [hfil, ← Finset.sum_mul, ← Finset.sum_div]
  have := (hW j).ne'
  unfold I_W at this
  field_simp

lemma I_fA_le (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty)
    (hpar : St.parR = parR d St.Sroot) (t : Δ.FIdx d St → Fin n → ℝ)
    (haF : ∀ j, 0 ≤ St.aF (t j) ∧ St.aF (t j) ≤ I_W Δ St j) (v : Fin n) :
    0 ≤ Δ.fA d St t v ∧ Δ.fA d St t v ≤ if v ∉ St.Sroot then d v (St.parR v) else 0 := by
  have hW := I_W_pos Δ St hd hR hpar
  have hterm : ∀ j : Δ.FIdx d St, v ∈ j.1 →
      0 ≤ d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) ∧
      d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) ≤ d v (St.parR v) := by
    intro j _
    have h1 := hW j
    unfold I_W at h1
    have h2 := haF j
    unfold I_W at h2
    have hdv := I_d_nonneg hd v (St.parR v)
    refine ⟨mul_nonneg (div_nonneg hdv h1.le) h2.1, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left h2.2 hdv
  unfold ACells.fA
  by_cases hex : ∃ j : Δ.FIdx d St, v ∈ j.1
  · obtain ⟨j0, hj0⟩ := hex
    rw [Finset.sum_eq_single j0 (fun j _ hj => by
      rw [if_neg]; exact fun h => hj (I_frag_unique Δ St h hj0)) (by simp), if_pos hj0,
      if_pos (I_frag_notR Δ St j0 hj0)]
    exact hterm j0 hj0
  · push Not at hex
    have : ∀ j : Δ.FIdx d St, (if v ∈ j.1 then
        d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) else 0) = 0 :=
      fun j => if_neg (hex j)
    simp only [this, Finset.sum_const_zero, le_refl, true_and]
    split_ifs <;> first | exact le_refl _ | exact I_d_nonneg hd _ _

end Frag

section IS
variable (m : ℕ) (b f : Fin n → ℝ)

noncomputable def I_prefLt (v : Fin n) : ℝ := ∑ u ∈ univ.filter (fun u : Fin n => u < v), b u

lemma I_prefix_eq (v : Fin n) : prefixB b v = I_prefLt b v + b v := by
  unfold prefixB I_prefLt
  have : univ.filter (fun u : Fin n => u ≤ v) = insert v (univ.filter (fun u : Fin n => u < v)) := by
    ext u; simp [le_iff_lt_or_eq, or_comm]
  rw [this, Finset.sum_insert (by simp), add_comm]

lemma I_prefix_le_prefLt (hb : ∀ w, 0 ≤ b w) {u v : Fin n} (huv : u < v) :
    prefixB b u ≤ I_prefLt b v :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact lt_of_le_of_lt hw huv)
    (fun w _ _ => hb w)

lemma I_prefix_le_total (hb : ∀ w, 0 ≤ b w) (v : Fin n) : prefixB b v ≤ ∑ u, b u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hb w)

lemma I_prefLt_nonneg (hb : ∀ w, 0 ≤ b w) (v : Fin n) : 0 ≤ I_prefLt b v :=
  Finset.sum_nonneg fun w _ => hb w

lemma I_ipt_eq (hb : ∀ w, 0 ≤ b w) (k : Fin (2 ^ m)) (v : Fin n)
    (h1 : ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m ≤ prefixB b v)
    (h2 : I_prefLt b v < ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m) : ipt m b k = some v := by
  unfold ipt
  simp only
  have hv : v ∈ univ.filter (fun w : Fin n => ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m ≤ prefixB b w) := by
    simp [h1]
  rw [dif_pos ⟨v, hv⟩]
  congr 1
  refine le_antisymm (Finset.min'_le _ _ hv) (Finset.le_min' _ _ _ fun w hw => ?_)
  by_contra hwv
  push Not at hwv
  have := I_prefix_le_prefLt b hb hwv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  linarith

lemma I_count (hb : ∀ w, 0 ≤ b w) (hB : 0 < ∑ u, b u) (v : Fin n) :
    b v * 2 ^ m / (∑ u, b u) - 1 ≤
      ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) := by
  set B := ∑ u, b u
  set x1 := I_prefLt b v * 2 ^ m / B
  set x2 := prefixB b v * 2 ^ m / B
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hx1 : 0 ≤ x1 := div_nonneg (mul_nonneg (I_prefLt_nonneg b hb v) h2m.le) hB.le
  have hx2 : x2 ≤ 2 ^ m := by
    rw [div_le_iff₀ hB, mul_comm]
    exact mul_le_mul_of_nonneg_left (I_prefix_le_total b hb v) h2m.le
  have hx2' : x2 = x1 + b v * 2 ^ m / B := by
    simp only [x1, x2]; rw [I_prefix_eq]; ring
  have hsub : Finset.Ico ⌊x1⌋₊ ⌊x2⌋₊ ⊆
      (univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).map Fin.valEmbedding := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hk2m : k < 2 ^ m := by
      have := Nat.floor_le_of_le (n := 2 ^ m) (by exact_mod_cast hx2 : x2 ≤ ((2 ^ m : ℕ) : ℝ))
      omega
    refine Finset.mem_map.mpr ⟨⟨k, hk2m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hka : (k : ℝ) + 1 ≤ x2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ⌊x2⌋₊ := by exact_mod_cast hk2
      push_cast at this
      have hbv : 0 ≤ b v * 2 ^ m / B := div_nonneg (mul_nonneg (hb v) h2m.le) hB.le
      have hx2nn : 0 ≤ x2 := by rw [hx2']; linarith
      exact this.trans (Nat.floor_le hx2nn)
    have hkb : x1 < (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one x1
      have h' : (⌊x1⌋₊ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    apply I_ipt_eq m b hb
    · simp only [Fin.val_mk]
      rw [div_le_iff₀ h2m]
      have := (le_div_iff₀ hB).mp hka
      linarith
    · simp only [Fin.val_mk]
      rw [lt_div_iff₀ h2m]
      have := (div_lt_iff₀ hB).mp hkb
      linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Ico] at hcard
  have hc : (⌊x2⌋₊ : ℝ) - ⌊x1⌋₊ ≤
      ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) := by
    rcases le_total ⌊x1⌋₊ ⌊x2⌋₊ with h | h
    · have := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_sub h] at this; exact this
    · have : (⌊x2⌋₊ : ℝ) ≤ ⌊x1⌋₊ := by exact_mod_cast h
      linarith [(Nat.cast_nonneg (α := ℝ) (univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card)]
  have := Nat.sub_one_lt_floor x2
  have := Nat.floor_le hx1
  linarith

lemma I_pmass_ge (hb : ∀ w, 0 ≤ b w) (hB : 0 < ∑ u, b u) (v : Fin n) :
    b v / (∑ u, b u) - 1 / 2 ^ m ≤ pmass m b v := by
  unfold pmass
  have h := I_count m b hb hB v
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [le_div_iff₀ h2m]
  have : (b v / (∑ u, b u) - 1 / 2 ^ m) * 2 ^ m = b v * 2 ^ m / (∑ u, b u) - 1 := by
    field_simp
  rw [this]; exact h

lemma I_ival_eq (k : Fin (2 ^ m)) :
    ival m b f k = ∑ v, if ipt m b k = some v then f v / pmass m b v else 0 := by
  unfold ival
  rcases h : ipt m b k with _ | w
  · simp
  · simp

lemma I_ival_mean (hpos : ∀ v, pmass m b v ≠ 0) :
    MTSPSMP.tmean (ival m b f) = ∑ v, f v := by
  unfold MTSPSMP.tmean
  simp_rw [I_ival_eq]
  rw [Finset.sum_comm]
  have : ∀ v, (∑ k : Fin (2 ^ m), if ipt m b k = some v then f v / pmass m b v else 0) =
      f v * 2 ^ m := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hp := hpos v
    unfold pmass at hp ⊢
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hc : ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) ≠ 0 := by
      intro h; apply hp; rw [h, zero_div]
    field_simp
  simp_rw [this]
  rw [← Finset.sum_mul]
  push_cast
  field_simp

lemma I_ival_nonneg (hf : ∀ v, 0 ≤ f v) (k : Fin (2 ^ m)) : 0 ≤ ival m b f k := by
  unfold ival
  rcases ipt m b k with _ | w
  · exact le_refl _
  · exact div_nonneg (hf w) (by unfold pmass; positivity)

lemma I_ival_le {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v, f v ≤ C * pmass m b v) (k : Fin (2 ^ m)) :
    ival m b f k ≤ C := by
  unfold ival
  split
  · rename_i w _
    have hp : 0 ≤ pmass m b w := by unfold pmass; positivity
    rcases hp.lt_or_eq with hp | hp
    · rw [div_le_iff₀ hp]; exact hf w
    · rw [← hp, div_zero]; exact hC
  · exact hC

end IS

lemma I_lg_pos (n : ℕ) : 1 ≤ lg n := by
  unfold lg
  exact Nat.succ_le_of_lt (Nat.clog_pos one_lt_two (by omega))

lemma I_npow_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ npow n x := by
  unfold npow
  exact one_le_zpow₀ (by norm_num) (Int.ceil_nonneg (mul_nonneg hx (Nat.cast_nonneg _)))

lemma I_npow_pos (x : ℝ) : 0 < npow n x := by
  unfold npow; exact zpow_pos (by norm_num) _

lemma I_npow_mono {x y : ℝ} (hxy : x ≤ y) : npow n x ≤ npow n y := by
  unfold npow
  exact zpow_le_zpow_right₀ (by norm_num)
    (Int.ceil_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)))

lemma I_npow_sq {x : ℝ} (hx : x ≤ 1 / 2) : npow n x ^ 2 ≤ (2 : ℝ) ^ (lg n + 1) := by
  unfold npow
  set k := ⌈x * (Nat.clog 2 n : ℝ)⌉
  have hcl : (Nat.clog 2 n : ℝ) ≤ lg n := by
    unfold lg; exact_mod_cast Nat.clog_mono_right 2 (by omega : n ≤ n + 2)
  have hcl0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  have hk : (k : ℝ) < x * (Nat.clog 2 n : ℝ) + 1 := Int.ceil_lt_add_one _
  have hk2 : (2 * k : ℝ) < (lg n : ℝ) + 2 := by
    have : x * (Nat.clog 2 n : ℝ) ≤ 1 / 2 * lg n := by
      rcases le_total 0 x with h0 | h0
      · exact mul_le_mul hx hcl hcl0 (by norm_num)
      · have : x * (Nat.clog 2 n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hcl0
        have : (0 : ℝ) ≤ 1 / 2 * lg n := by positivity
        linarith
    linarith
  have hk2' : 2 * k ≤ ((lg n + 1 : ℕ) : ℤ) := by
    have : (2 * k : ℤ) < (lg n : ℤ) + 2 := by exact_mod_cast hk2
    push_cast; omega
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ (by norm_num)
  rw [mul_comm]; exact_mod_cast hk2'

lemma I_pow_big : ∀ c : ℕ, 20 ≤ c → (32 * c + 1) ^ 2 ≤ 2 ^ (c + 1) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    rw [pow_succ]
    have : (32 * (c + 1) + 1) ^ 2 ≤ (32 * c + 1) ^ 2 * 2 := by nlinarith
    exact this.trans (Nat.mul_le_mul_right 2 ih)

lemma I_mA_big (hc : 20 ≤ lg n) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    2 * (n : ℝ) * (2 * (npow n x * 16 * lg n) + 1) ≤ (2 : ℝ) ^ (2 * lg n + 2) := by
  have hn : (n : ℝ) + 2 ≤ 2 ^ lg n := by
    unfold lg; exact_mod_cast Nat.le_pow_clog one_lt_two (n + 2)
  have hN1 := I_npow_ge_one (n := n) hx0
  have hN2 := I_npow_sq (n := n) hx
  have hbig : ((32 * lg n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (lg n + 1) := by
    exact_mod_cast I_pow_big (lg n) hc
  push_cast at hbig
  set N := npow n x
  set c : ℝ := (lg n : ℝ)
  set Y : ℝ := 2 ^ (lg n + 1)
  have hY : (2 : ℝ) ^ (2 * lg n + 2) = Y * Y := by simp only [Y]; rw [← pow_add]; ring_nf
  have hY2 : Y = 2 * 2 ^ lg n := by simp only [Y]; rw [pow_succ]; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hNc : 32 * N * c + 1 ≤ Y := by
    rcases le_total N (32 * c + 1) with h | h
    · nlinarith
    · nlinarith
  rw [hY]
  have h2n : 2 * (n : ℝ) ≤ Y := by rw [hY2]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc 2 * (n : ℝ) * (2 * (N * 16 * c) + 1) = 2 * (n : ℝ) * (32 * N * c + 1) := by ring
    _ ≤ Y * Y := mul_le_mul h2n hNc (by positivity) (by linarith)

lemma I_amax_le (ε : ℝ) : amax ε ≤ 1 / 10 ^ 6 := by
  unfold amax
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma I_n_big {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : 2 ^ 20 ≤ n := by
  have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
  have hεa : ε * a ≤ 1 / 10 ^ 13 := by
    calc ε * a ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha6 ha.le (by positivity)
      _ = 1 / 10 ^ 13 := by norm_num
  have hinv : (10 : ℝ) ^ 13 ≤ 1 / (ε * a) := by
    rw [le_div_iff₀ (by positivity)]
    calc (10 : ℝ) ^ 13 * (ε * a) ≤ 10 ^ 13 * (1 / 10 ^ 13) :=
          mul_le_mul_of_nonneg_left hεa (by positivity)
      _ = 1 := by norm_num
  have hexp : (1 : ℝ) ≤ 1000 / a := by
    rw [le_div_iff₀ ha]; linarith
  have hbase : (1 : ℝ) ≤ 1 / (ε * a) := le_trans (by norm_num) hinv
  have hpow : (2 : ℝ) ^ 20 ≤ (1 / (ε * a)) ^ (1000 / a) := by
    calc (2 : ℝ) ^ 20 ≤ 10 ^ 13 := by norm_num
      _ ≤ 1 / (ε * a) := hinv
      _ = (1 / (ε * a)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase hexp
  have h1 : ((2 ^ 20 : ℕ) : ℝ) ≤ ((Par.std ε a).n0 : ℝ) := by
    have : (2 : ℝ) ^ 20 ≤ ((Par.std ε a).n0 : ℝ) := hpow.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h2 : (2 ^ 20 : ℕ) ≤ (Par.std ε a).n0 := by exact_mod_cast h1
  exact h2.trans hn

lemma I_lg_big (hn : 2 ^ 20 ≤ n) : 20 ≤ lg n := by
  by_contra h
  push Not at h
  have h1 : n + 2 ≤ 2 ^ lg n := by unfold lg; exact Nat.le_pow_clog one_lt_two (n + 2)
  have h2 : 2 ^ lg n ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma I_prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (p : A → Prop) :
    prob (fun x : A × B => p x.1) = prob p := by
  unfold prob
  have : (univ.filter (fun x : A × B => p x.1)) = (univ.filter p) ×ˢ (univ : Finset B) := by
    ext x; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma I_dS_nonneg (hd : DoublingMST.IsMetric d) (S : Finset (Fin n)) (v : Fin n) : 0 ≤ dS d S v := by
  unfold dS
  split_ifs with h
  · exact Finset.le_inf' _ _ fun x _ => I_d_nonneg hd _ _
  · exact le_refl _

theorem Ahat_acc_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat)
    (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St)
    (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ |AhatAlg P d Mhat im St ωc ωe.1 - im.A St ωc| ≤ P.ε * Mhat) ≤ 1 / 24 := by
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hε := hP.hε
  obtain ⟨hRdef, hR, hpar, hσ, z, hz, htree⟩ := I_outcome_run hSt
  obtain ⟨hroot, htpar, -⟩ := I_ftree_spec (d := d) St.Sroot z hz
  rw [← htree] at hroot htpar
  have hroot' : St.tree.root ∈ St.Sroot := hroot ▸ hz
  have htpar' : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v := fun v hv => by
    rw [htpar v hv, hpar]
  have hM0 := I_mst_nonneg hd
  have hMh0 : 0 ≤ Mhat := hM0.trans hM1

  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hP.hε7 ha haa hn'
  have hlg := I_lg_big hn20
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : P.a0 = a * 10 ^ (⌈1 / P.ε⌉₊ + 2) := congrArg Par.a0 hPstd
  have hmA : P.mA n = 2 * lg n + 2 := congrFun (congrArg Par.mA hPstd) n
  have hsA : P.sA n = ⌈npow n (2 * a * 10 ^ (⌈1 / P.ε⌉₊ + 2)) / P.ε ^ 2⌉₊ * 2000 * lg n ^ 2 :=
    congrFun (congrArg Par.sA hPstd) n
  have ha0nn : 0 ≤ P.a0 := by rw [ha0]; positivity
  have ha0half : P.a0 ≤ 1 / 2 := by
    rw [ha0]
    calc a * 10 ^ (⌈1 / P.ε⌉₊ + 2) ≤ amax P.ε * 10 ^ (⌈1 / P.ε⌉₊ + 2) :=
          mul_le_mul_of_nonneg_right haa (by positivity)
      _ = 1 / 10 ^ 6 := by unfold amax; field_simp
      _ ≤ 1 / 2 := by norm_num

  have hσnn : 0 ≤ St.σ := by rw [hσ]; exact div_nonneg (mul_nonneg hε.le hMh0) (by positivity)
  set Δ := im.cells St ωc
  set t := im.short St ωc
  have haF : ∀ j, 0 ≤ St.aF (t j) ∧ St.aF (t j) ≤ I_W Δ St j := fun j =>
    I_aF_bounds Δ St hR hpar hroot' htpar' hσnn j (him.short_adm ωb St hSt ωc j)
  set fv := Δ.fA d St t
  have hfsum : ∑ v, fv v = im.A St ωc := I_fA_sum Δ St hd hR hpar t
  have hfb : ∀ v, 0 ≤ fv v ∧ fv v ≤ if v ∉ St.Sroot then d v (St.parR v) else 0 :=
    I_fA_le Δ St hd hR hpar t haF
  have hfdS : ∀ v, fv v ≤ dS d St.Sroot v := by
    intro v
    have h := (hfb v).2
    by_cases hv : v ∈ St.Sroot
    · rw [if_neg (fun h' => h' hv)] at h; exact h.trans (I_dS_nonneg hd _ _)
    · rw [if_pos hv, hpar] at h; exact h.trans (I_parR_le_dS hd hR hv)
  have hA0 : 0 ≤ im.A St ωc := by rw [← hfsum]; exact Finset.sum_nonneg fun v _ => (hfb v).1
  have hA_le : im.A St ωc ≤ DoublingMST.mstWeight d := by
    rw [← hfsum]
    calc ∑ v, fv v ≤ ∑ v, (if v ∉ St.Sroot then d v (St.parR v) else 0) :=
          Finset.sum_le_sum fun v _ => (hfb v).2
      _ = ∑ v ∈ univ.filter (fun v => v ∉ St.Sroot), d v (parR d St.Sroot v) := by
          rw [Finset.sum_filter, hpar]
      _ ≤ _ := I_sum_parR_le_mst hd hR
  rcases hMh0.lt_or_eq with hMpos | hMz
  swap
  ·
    have hAz : im.A St ωc = 0 := le_antisymm (hA_le.trans (hM1.trans hMz.symm.le)) hA0
    have hfz : ∀ v, fv v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => (hfb v).1)).mp (hfsum.trans hAz)
      exact this v (Finset.mem_univ _)
    have hAh : ∀ u, AhatAlg P d Mhat im St ωc u = 0 := by
      intro u
      unfold AhatAlg Ahat
      have : ∀ k, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv k = 0 := by
        intro k; unfold ival; split
        · rw [hfz, zero_div]
        · rfl
      have hs : ∑ i, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv (u i) = 0 :=
        Finset.sum_eq_zero fun i _ => this (u i)
      show (∑ i, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv (u i)) / (P.sA n) = 0
      rw [hs, zero_div]
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; norm_num)
    intro ωe h
    apply h
    rw [hAh, hAz, ← hMz]; simp

  set b : Fin n → ℝ := fun v => dS d St.Sroot v + Mhat / n with hbdef
  set m := P.mA n
  set r := P.sA n
  set L := npow n P.a0 * 16 * lg n
  have hb0 : ∀ v, 0 ≤ b v := fun v => add_nonneg (I_dS_nonneg hd _ _) (div_nonneg hMh0 hnpos.le)
  have hbM : ∀ v, Mhat / n ≤ b v := fun v => le_add_of_nonneg_left (I_dS_nonneg hd _ _)
  have hsumdS : ∑ v, dS d St.Sroot v ≤ 2 * L * DoublingMST.mstWeight d := by
    obtain ⟨-, -, h, -⟩ := hb
    rw [hRdef]; exact h
  have hL0 : 0 ≤ L := by have := I_npow_pos (n := n) P.a0; positivity
  have hBeq : ∑ v, b v = ∑ v, dS d St.Sroot v + Mhat := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  set B := ∑ v, b v
  have hB_le : B ≤ (2 * L + 1) * Mhat := by
    rw [hBeq]; nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 2 * L)]
  have hBpos : 0 < B := by rw [hBeq]; linarith [Finset.sum_nonneg fun v (_ : v ∈ univ) => I_dS_nonneg hd St.Sroot v]
  have hmbig : 2 * (n : ℝ) * (2 * L + 1) ≤ 2 ^ m := by
    simp only [m, hmA, L]; exact I_mA_big hlg ha0nn ha0half
  have hpm : ∀ v, b v / (2 * B) ≤ pmass m b v := by
    intro v
    have h1 := I_pmass_ge m b hb0 hBpos v
    have key : 2 * B ≤ b v * 2 ^ m := by
      calc 2 * B ≤ 2 * ((2 * L + 1) * Mhat) := by linarith
        _ = Mhat / n * (2 * n * (2 * L + 1)) := by field_simp
        _ ≤ b v * 2 ^ m := mul_le_mul (hbM v) hmbig (by positivity) (hb0 v)
    have h2 : 1 / (2 : ℝ) ^ m ≤ b v / (2 * B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : b v / (2 * B) = b v / B - b v / (2 * B) := by field_simp; ring
    linarith
  have hpmpos : ∀ v, pmass m b v ≠ 0 := fun v =>
    (lt_of_lt_of_le (div_pos (lt_of_lt_of_le (by positivity) (hbM v)) (by positivity)) (hpm v)).ne'
  have hfC : ∀ v, fv v ≤ 2 * B * pmass m b v := by
    intro v
    calc fv v ≤ b v := (hfdS v).trans (le_add_of_nonneg_right (by positivity))
      _ = 2 * B * (b v / (2 * B)) := by field_simp
      _ ≤ 2 * B * pmass m b v := mul_le_mul_of_nonneg_left (hpm v) (by positivity)
  have hival0 := I_ival_nonneg m b fv (fun v => (hfb v).1)
  have hivalC := I_ival_le m b fv (by positivity : 0 ≤ 2 * B) hfC
  have hmean : MTSPSMP.tmean (ival m b fv) = im.A St ωc := (I_ival_mean m b fv hpmpos).trans hfsum

  have hrpos : 0 < r := by
    simp only [r, hsA]
    refine Nat.mul_pos (Nat.mul_pos (Nat.ceil_pos.mpr ?_) (by norm_num)) (pow_pos (I_lg_pos n) 2)
    exact div_pos (lt_of_lt_of_le one_pos (I_npow_ge_one (by positivity))) (by positivity)
  have hK : 0 < 2 ^ m := by positivity
  have hcheb := MTSPSMP.cheb_mean (2 ^ m) r hK hrpos (ival m b fv) (P.ε * Mhat) (by positivity)
  have htvar := MTSPSMP.tvar_le_mul_mean (2 ^ m) hK (ival m b fv) (2 * B) hival0 hivalC
  rw [hmean] at htvar hcheb

  have hpar_ineq : 48 * (2 * L + 1) ≤ (r : ℝ) * P.ε ^ 2 := by
    have h2a : 2 * a * 10 ^ (⌈1 / P.ε⌉₊ + 2) = 2 * P.a0 := by rw [ha0]; ring
    have hr : (r : ℝ) = ⌈npow n (2 * P.a0) / P.ε ^ 2⌉₊ * 2000 * (lg n : ℝ) ^ 2 := by
      simp only [r, hsA, h2a]; push_cast; ring
    have hceil := Nat.le_ceil (npow n (2 * P.a0) / P.ε ^ 2)
    set N2 := npow n (2 * P.a0)
    have hN := I_npow_mono (n := n) (by linarith : P.a0 ≤ 2 * P.a0)
    have hN1 := I_npow_ge_one (n := n) ha0nn
    have hlg1 : (1 : ℝ) ≤ lg n := by exact_mod_cast I_lg_pos n
    have hε2 : 0 < P.ε ^ 2 := by positivity
    have hrε : N2 * 2000 * (lg n : ℝ) ^ 2 ≤ (r : ℝ) * P.ε ^ 2 := by
      rw [hr]
      have : N2 = N2 / P.ε ^ 2 * P.ε ^ 2 := by field_simp
      calc N2 * 2000 * (lg n : ℝ) ^ 2 = N2 / P.ε ^ 2 * P.ε ^ 2 * 2000 * (lg n : ℝ) ^ 2 := by
            rw [← this]
        _ ≤ ⌈N2 / P.ε ^ 2⌉₊ * P.ε ^ 2 * 2000 * (lg n : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    simp only [L]
    nlinarith [mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ lg n),
      mul_le_mul_of_nonneg_left hlg1 (by have := I_npow_pos (n := n) (2 * P.a0); positivity :
        (0 : ℝ) ≤ N2 * lg n)]

  have h24 : 24 * MTSPSMP.tvar (ival m b fv) ≤ (r : ℝ) * (P.ε * Mhat) ^ 2 := by
    have h1 : 2 * B * im.A St ωc ≤ 2 * ((2 * L + 1) * Mhat) * Mhat :=
      mul_le_mul (by linarith) (hA_le.trans hM1) hA0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hpar_ineq (by positivity : (0 : ℝ) ≤ Mhat ^ 2)]
  refine (I_prob_fst (fun u : Tup m r => ¬ |AhatAlg P d Mhat im St ωc u - im.A St ωc| ≤ P.ε * Mhat)).trans_le ?_
  unfold prob
  have hcardT : (Fintype.card (Tup m r) : ℝ) = ((2 ^ m : ℕ) : ℝ) ^ r := by
    simp [Tup, Fintype.card_fun, Fintype.card_fin]
  rw [hcardT, div_le_iff₀ (by positivity)]
  have hKr : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ r := by positivity
  have hden : (0 : ℝ) < r * (P.ε * Mhat) ^ 2 := by positivity
  have hfin2 : ((2 ^ m : ℕ) : ℝ) ^ r * MTSPSMP.tvar (ival m b fv) / (r * (P.ε * Mhat) ^ 2) ≤
      1 / 24 * ((2 ^ m : ℕ) : ℝ) ^ r := by
    rw [div_le_iff₀ hden]
    have := mul_le_mul_of_nonneg_left h24 hKr.le
    linarith
  refine le_trans ?_ (hcheb.trans hfin2)
  refine Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu ⊢
  exact hu.le

end IAhat

end MTSPS9E

end ASM36


section ASM47
-- from Solutions.S8.R2_Tree

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPR2
open MetricTSPSublinear MTSP814E MTSP814E.RTree MTSP811E

variable {n : ℕ}

section Gen
variable {V : Type*} [Fintype V] {T : RTree V}

lemma mem_up_step {r u y : V} (hr : T.IsAnc r u) (hu : u ≠ r) :
    y ∈ T.up r u ↔ y = u ∨ y ∈ T.up r (T.par u) := by
  obtain ⟨-, -, heq, -⟩ := up_step hr hu
  rw [heq, Finset.mem_insert]

lemma up_sub {o u : V} (F : Finset V) (hFpar : ∀ x ∈ F, x ≠ o → T.par x ∈ F)
    (hFo : ∀ x ∈ F, T.IsAnc o x) (hu : u ∈ F) : ∀ y ∈ T.up o u, y ∈ F ∧ y ≠ o := by
  refine up_induction o (P := fun u => u ∈ F → ∀ y ∈ T.up o u, y ∈ F ∧ y ≠ o) ?_ ?_ u (hFo u hu) hu
  · intro _ y hy; rw [up_self] at hy; exact absurd hy (Finset.notMem_empty _)
  · intro u hr hne ih huF y hy
    rcases (mem_up_step hr hne).mp hy with rfl | hy
    · exact ⟨huF, hne⟩
    · exact ih (hFpar u huF hne) y hy

lemma isAnc_iff_par' {x u : V} (hu : u ≠ x) : T.IsAnc x u ↔ T.IsAnc x (T.par u) :=
  ⟨fun h => isAnc_par_of_ne h (Ne.symm hu), isAnc_of_par⟩

lemma up_eq_of_agree {T' : RTree V} {x : V} : ∀ u, T'.IsAnc x u →
    (∀ y ∈ T'.up x u, T'.par y = T.par y) → T.IsAnc x u ∧ T.up x u = T'.up x u := by
  refine up_induction x ?_ ?_
  · intro _; exact ⟨isAnc_refl _, by rw [up_self, up_self]⟩
  intro w hxw hne ih hag
  have hw : T'.par w = T.par w := hag w ((mem_up_step hxw hne).mpr (Or.inl rfl))
  obtain ⟨h1, h2⟩ := ih (fun y hy => hag y ((mem_up_step hxw hne).mpr (Or.inr hy)))
  rw [hw] at h1 h2
  have hTxw : T.IsAnc x w := isAnc_of_par h1
  refine ⟨hTxw, ?_⟩
  ext y
  rw [mem_up_step hTxw hne, mem_up_step hxw hne, hw, h2]

lemma isAnc_iff_of_cross {T' : RTree V} {a y : V} : ∀ w, T'.IsAnc a w →
    (∀ w' ∈ T'.up a w, (T.par w' = T'.par w' ∧ w' ≠ y) ∨ (T.par (T'.par w') = w' ∧ T'.par w' ≠ y)) →
    (T.IsAnc y w ↔ T.IsAnc y a) := by
  refine up_induction a ?_ ?_
  · intro _; exact Iff.rfl
  intro w haw hne ih hc
  have IH := ih (fun w' hw' => hc w' ((mem_up_step haw hne).mpr (Or.inr hw')))
  rcases hc w ((mem_up_step haw hne).mpr (Or.inl rfl)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [isAnc_iff_par' h2, h1]; exact IH
  · rw [← IH, isAnc_iff_par' h2, h1]

lemma ne_root_of_anc {o x : V} (h : T.IsAnc o x) (hx : x ≠ o) : x ≠ T.root := by
  rintro rfl; exact hx (eq_root_of_isAnc_root h).symm

end Gen

section FragG
variable {V : Type*} [Fintype V] {T T' : RTree V} {F : Finset V} {o : V}
  (hFpar' : ∀ x ∈ F, x ≠ o → T'.par x ∈ F) (hFo' : ∀ x ∈ F, T'.IsAnc o x)
  (hlink' : ∀ x ∈ F, x ≠ o → T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x))
include hFpar' hFo' hlink'

omit hlink' hFpar' in
lemma ne_root'' {x : V} (hx : x ∈ F) (hxo : x ≠ o) : x ≠ T'.root := ne_root_of_anc (hFo' x hx) hxo

lemma not_agree_par {x : V} (hx : x ∈ F) (hxo : x ≠ o) (hdis : T'.par x ≠ T.par x) :
    T'.par (T'.par x) ≠ T.par (T'.par x) := by
  intro hag
  rcases hlink' x hx hxo with h | ⟨-, h⟩
  · exact hdis h.symm
  · rw [h] at hag
    exact ne_root'' hFo' hx hxo (eq_root_of_isAnc_par ⟨1, hag⟩)

lemma agree_below {x u : V} (huF : u ∈ F) (hxF : x ∈ F) (hxo : x ≠ o) (hag : T'.par x = T.par x)
    (hu : x ∈ T'.up o u) : ∀ y ∈ T'.up x u, T'.par y = T.par y := by
  have hxu : T'.IsAnc x u := (mem_up.mp hu).2.1
  have key : ∀ w, T'.IsAnc x w → w ∈ F → w ≠ o → T'.par w ≠ T.par w → T'.par x ≠ T.par x := by
    refine up_induction x ?_ ?_
    · intro _ _ h; exact h
    · intro w hxw hwx ih hwF hwo hd
      have hpF := hFpar' w hwF hwo
      have hxp : T'.IsAnc x (T'.par w) := isAnc_par_of_ne hxw (Ne.symm hwx)
      have hpo : T'.par w ≠ o := by
        intro e; rw [e] at hxp; exact hxo (isAnc_antisymm hxp (hFo' x hxF))
      exact ih hpF hpo (not_agree_par hFpar' hFo' hlink' hwF hwo hd)
  intro y hy
  have hxy : T'.IsAnc x y := (isAnc_of_mem_up hxu hy).1
  have hyu : y ∈ T'.up o u := by
    rw [mem_up] at hy hu ⊢
    exact ⟨hy.1, hy.2.1, fun h => hu.2.2 (isAnc_trans hxy h)⟩
  have hyF := up_sub F hFpar' hFo' huF y hyu
  by_contra hd
  exact key y hxy hyF.1 hyF.2 hd hag

lemma agree_ne_root {y : V} (hy : y ∈ F) (hyo : y ≠ o) (hag : T'.par y = T.par y) : y ≠ T.root := by
  intro e
  apply ne_root'' hFo' hy hyo
  have : T'.par y = y := by rw [hag, e, T.par_root]
  exact eq_root_of_isAnc_par ⟨0, this⟩

lemma not_isAnc_root_of_agree {y : V} (hy : y ∈ F) (hyo : y ≠ o) (hag : T'.par y = T.par y) :
    ¬ T.IsAnc y o := by
  intro hyo'
  have hpF := hFpar' y hy hyo
  have hc := isAnc_iff_of_cross (T := T) (T' := T') (a := o) (y := y) (T'.par y) (hFo' _ hpF) (by
    intro w' hw'
    obtain ⟨hw'F, hw'o⟩ := up_sub F hFpar' hFo' hpF w' hw'
    have hwy : w' ≠ y := by
      rintro rfl
      exact ne_root'' hFo' hy hyo (eq_root_of_isAnc_par (mem_up.mp hw').2.1)
    rcases hlink' w' hw'F hw'o with h | ⟨-, h⟩
    · left; exact ⟨h, hwy⟩
    · right; refine ⟨h, fun e => ?_⟩
      rw [e] at h
      have : T'.par (T'.par w') = w' := by rw [e, hag, h]
      exact ne_root'' hFo' hw'F hw'o (eq_root_of_isAnc_par ⟨1, this⟩))
  rw [hag] at hc
  exact agree_ne_root hFpar' hFo' hlink' hy hyo hag (eq_root_of_isAnc_par (hc.mpr hyo'))

lemma mem_up'_of_agree {y b : V} (hy : y ∈ F) (hyo : y ≠ o) (hag : T'.par y = T.par y)
    (hb : b ∈ F) (hyb : T.IsAnc y b) : y ∈ T'.up o b := by
  by_contra hyu
  apply not_isAnc_root_of_agree hFpar' hFo' hlink' hy hyo hag
  refine (isAnc_iff_of_cross (T := T) (T' := T') (a := o) (y := y) b (hFo' b hb) ?_).mp hyb
  intro w' hw'
  obtain ⟨hw'F, hw'o⟩ := up_sub F hFpar' hFo' hb w' hw'
  have hwy : w' ≠ y := by rintro rfl; exact hyu hw'
  rcases hlink' w' hw'F hw'o with h | ⟨-, h⟩
  · left; exact ⟨h, hwy⟩
  · right; refine ⟨h, fun e => ?_⟩
    rw [e] at h
    have : T'.par (T'.par w') = w' := by rw [e, hag, h]
    exact ne_root'' hFo' hw'F hw'o (eq_root_of_isAnc_par ⟨1, this⟩)

lemma up_eq_of_agree_frag {x u : V} (huF : u ∈ F) (hag : T'.par x = T.par x) (hxu : x ∈ T'.up o u) :
    T.IsAnc x u ∧ T.up x u = T'.up x u := by
  obtain ⟨hxF, hxo⟩ := up_sub F hFpar' hFo' huF x hxu
  exact up_eq_of_agree u (mem_up.mp hxu).2.1 (agree_below hFpar' hFo' hlink' huF hxF hxo hag hxu)

lemma up'_sub_H {H : Finset (V)} {b : V} (hb : b ∈ F)
    (hT : ∀ y, y ≠ T.root → T.IsAnc y b → y ∈ H)
    (hdis : ∀ x ∈ F, x ≠ o → T'.par x ≠ T.par x → x ∈ H) : ∀ y ∈ T'.up o b, y ∈ H := by
  intro y hy
  obtain ⟨hyF, hyo⟩ := up_sub F hFpar' hFo' hb y hy
  by_cases hag : T'.par y = T.par y
  · exact hT y (agree_ne_root hFpar' hFo' hlink' hyF hyo hag)
      (up_eq_of_agree_frag hFpar' hFo' hlink' hb hag hy).1
  · exact hdis y hyF hyo hag

end FragG

section One
variable {T : RTree (Fin n)}

lemma anc_insert {u : Fin n} (hu : u ≠ T.root) : T.anc u = insert u (T.anc (T.par u)) := by
  ext y
  rw [Finset.mem_insert, mem_anc, mem_anc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases isAnc_cases h2 with rfl | h
    · left; rfl
    · right; exact ⟨h1, h⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hu, isAnc_refl _⟩
    · exact ⟨h1, isAnc_of_par h2⟩

lemma not_mem_anc_par {u : Fin n} (hu : u ≠ T.root) : u ∉ T.anc (T.par u) := by
  rw [mem_anc]; rintro ⟨-, h⟩; exact hu (eq_root_of_isAnc_par h)

lemma symmDiff_anc_sub {o u w : Fin n} (hu : T.IsAnc o u) (hw : T.IsAnc o w) :
    symmDiff (T.anc u) (T.anc w) ⊆ T.up o u ∪ T.up o w := by
  intro y hy
  rw [Finset.mem_symmDiff] at hy
  rw [Finset.mem_union, mem_up, mem_up]
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨(mem_anc.mp h1).1, (mem_anc.mp h1).2, fun h => h2 (mem_anc.mpr ⟨(mem_anc.mp h1).1,
      isAnc_trans h hw⟩)⟩
  · right
    refine ⟨(mem_anc.mp h1).1, (mem_anc.mp h1).2, fun h => h2 (mem_anc.mpr ⟨(mem_anc.mp h1).1,
      isAnc_trans h hu⟩)⟩

lemma symmDiff_anc_eq {o u w : Fin n} (hu : T.IsAnc o u) (hw : T.IsAnc o w) :
    symmDiff (T.anc u) (T.anc w) = symmDiff (T.up o u) (T.up o w) := by
  ext y
  rw [Finset.mem_symmDiff, Finset.mem_symmDiff, mem_up, mem_up, mem_anc, mem_anc]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · left; exact ⟨⟨a.1, a.2, fun h => b ⟨a.1, isAnc_trans h hw⟩⟩, fun h => b ⟨h.1, h.2.1⟩⟩
    · right; exact ⟨⟨a.1, a.2, fun h => b ⟨a.1, isAnc_trans h hu⟩⟩, fun h => b ⟨h.1, h.2.1⟩⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · left; exact ⟨⟨a.1, a.2.1⟩, fun h => b ⟨h.1, h.2, a.2.2⟩⟩
    · right; exact ⟨⟨a.1, a.2.1⟩, fun h => b ⟨h.1, h.2, a.2.2⟩⟩

end One

section Frag
variable {T T' : RTree (Fin n)} {F : Finset (Fin n)} {o : Fin n}
  (hFpar' : ∀ x ∈ F, x ≠ o → T'.par x ∈ F) (hFo' : ∀ x ∈ F, T'.IsAnc o x)
  (hlink : ∀ x ∈ F, x ≠ o → s(x, T'.par x) ∈ edges T)
include hFpar' hFo' hlink

lemma link_cases {x : Fin n} (hx : x ∈ F) (hxo : x ≠ o) :
    T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x) := by
  obtain ⟨y, hy, hye⟩ := mem_edges.mp (hlink x hx hxo)
  rcases Sym2.eq_iff.mp hye with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · left; exact h
  · right; exact ⟨hy, h⟩

omit hlink in
lemma ne_root' {x : Fin n} (hx : x ∈ F) (hxo : x ≠ o) : x ≠ T'.root := ne_root_of_anc (hFo' x hx) hxo

lemma link' : ∀ x ∈ F, x ≠ o → T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x) :=
  fun _ hx hxo => link_cases hFpar' hFo' hlink hx hxo

theorem transport_up : ∀ u ∈ F,
    (T'.up o u).image (edgeOf T') = (symmDiff (T.anc u) (T.anc o)).image (edgeOf T) := by
  intro u hu
  refine up_induction o (T := T') (P := fun u => u ∈ F →
    (T'.up o u).image (edgeOf T') = (symmDiff (T.anc u) (T.anc o)).image (edgeOf T)) ?_ ?_ u
    (hFo' u hu) hu
  · intro _; rw [up_self, symmDiff_self]; rfl
  intro u hr hne ih huF
  obtain ⟨hur', -, heq, hnot⟩ := up_step hr hne
  have hpF : T'.par u ∈ F := hFpar' u huF hne
  have IH := ih hpF
  have hL : (T'.up o u).image (edgeOf T') =
      insert (edgeOf T' u) ((T'.up o (T'.par u)).image (edgeOf T')) := by
    ext e; simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (mem_up_step hr hne).mp hy with rfl | hy
      · left; rfl
      · right; exact ⟨y, hy, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨u, (mem_up_step hr hne).mpr (Or.inl rfl), rfl⟩
      · exact ⟨y, (mem_up_step hr hne).mpr (Or.inr hy), rfl⟩
  rw [hL, IH]
  have hnotin : edgeOf T' u ∉ (symmDiff (T.anc (T'.par u)) (T.anc o)).image (edgeOf T) := by
    rw [← IH]; intro h
    obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
    exact hnot (edgeOf_injective hze ▸ hz)
  rcases link_cases hFpar' hFo' hlink huF hne with h | ⟨hpr, h⟩
  ·
    have hur : u ≠ T.root := by
      intro e; apply hur'
      have h2 : T'.par u = u := by rw [← h, e, T.par_root]
      exact eq_root_of_isAnc_par ⟨0, h2⟩
    have he : edgeOf T' u = edgeOf T u := by unfold edgeOf; rw [h]
    rw [he] at hnotin ⊢
    have hu1 : u ∉ symmDiff (T.anc (T'.par u)) (T.anc o) := fun hm =>
      hnotin (Finset.mem_image_of_mem _ hm)
    have hu2 : u ∉ T.anc (T'.par u) := by rw [← h]; exact not_mem_anc_par hur
    have hu3 : u ∉ T.anc o := by
      intro hm; exact hu1 (Finset.mem_symmDiff.mpr (Or.inr ⟨hm, hu2⟩))
    rw [← Finset.image_insert]
    congr 1
    rw [anc_insert hur, h]
    ext y
    rcases eq_or_ne y u with rfl | hyu
    · simp [Finset.mem_symmDiff, hu3]
    · simp [Finset.mem_symmDiff, hyu]
  ·
    have he : edgeOf T' u = edgeOf T (T'.par u) := by
      unfold edgeOf; rw [h]; exact Sym2.eq_swap
    rw [he] at hnotin ⊢
    have hp1 : T'.par u ∉ symmDiff (T.anc (T'.par u)) (T.anc o) := fun hm =>
      hnotin (Finset.mem_image_of_mem _ hm)
    have hp2 : T'.par u ∈ T.anc (T'.par u) := mem_anc.mpr ⟨hpr, isAnc_refl _⟩
    have hp3 : T'.par u ∈ T.anc o := by
      by_contra hm; exact hp1 (Finset.mem_symmDiff.mpr (Or.inl ⟨hp2, hm⟩))
    have hpu : T.anc (T'.par u) = insert (T'.par u) (T.anc u) := by rw [anc_insert hpr, h]
    have hpu' : T'.par u ∉ T.anc u := by have := not_mem_anc_par (T := T) hpr; rwa [h] at this
    rw [← Finset.image_insert]
    congr 1
    rw [hpu]
    ext y
    rcases eq_or_ne y (T'.par u) with rfl | hyp
    · simp [Finset.mem_symmDiff, hp3, hpu']
    · simp [Finset.mem_symmDiff, hyp]

theorem transport_symmDiff {u w : Fin n} (hu : u ∈ F) (hw : w ∈ F) :
    (symmDiff (T'.anc u) (T'.anc w)).image (edgeOf T') =
      (symmDiff (T.anc u) (T.anc w)).image (edgeOf T) := by
  rw [symmDiff_anc_eq (hFo' u hu) (hFo' w hw), Finset.image_symmDiff _ _ edgeOf_injective,
    transport_up hFpar' hFo' hlink u hu, transport_up hFpar' hFo' hlink w hw,
    ← Finset.image_symmDiff _ _ edgeOf_injective]
  congr 1
  ext y; simp only [Finset.mem_symmDiff]; tauto

theorem sum_transport {M : Type*} [AddCommMonoid M] (g : Sym2 (Fin n) → M) {u w : Fin n}
    (hu : u ∈ F) (hw : w ∈ F) :
    ∑ y ∈ symmDiff (T'.anc u) (T'.anc w), g (edgeOf T' y) =
      ∑ x ∈ symmDiff (T.anc u) (T.anc w), g (edgeOf T x) := by
  rw [← Finset.sum_image (fun a _ b _ h => edgeOf_injective h),
    ← Finset.sum_image (fun a _ b _ h => edgeOf_injective h), transport_symmDiff hFpar' hFo' hlink hu hw]

lemma symmDiff_up' {u : Fin n} (hu : u ∈ F) : symmDiff (T'.anc u) (T'.anc o) = T'.up o u := by
  ext y
  rw [Finset.mem_symmDiff, mem_up, mem_anc, mem_anc]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨a.1, a.2, fun h => b ⟨a.1, h⟩⟩
    · exact absurd ⟨a.1, isAnc_trans a.2 (hFo' u hu)⟩ b
  · rintro ⟨a, b, c⟩; left; exact ⟨⟨a, b⟩, fun h => c h.2⟩

end Frag

end MTSPR2

end ASM47


section ASM49
-- from Solutions.S8.C_S813

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSPS8C
open MetricTSPSublinear MTSP813

variable {n : ℕ}

noncomputable def crossPairsR (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) :
    Finset (Fin n × Fin n) :=
  (crossPairs E F).filter (fun p => p.1 ≠ o)

lemma pathEdges_self (E : Finset (Sym2 (Fin n))) (u : Fin n) : pathEdges E u u = ∅ := by
  ext e
  simp only [mem_pathEdges, Finset.notMem_empty, iff_false, not_and, not_not]
  intro _
  exact SimpleGraph.Reachable.refl _

lemma treeDist_self (E : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ) (u : Fin n) :
    treeDist E f u u = 0 := by
  unfold treeDist; rw [pathEdges_self]; simp

lemma fragment_bound_R (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (E : Finset (Sym2 (Fin n))) (hT : (graphOf E).IsTree)
    (U : Sym2 (Fin n) → ℝ) (hU : ∀ e ∈ E, 0 ≤ U e ∧ U e ≤ DoublingMST.edgeCost d e)
    (hUd : ∀ u v, treeDist E U u v ≤ d u v)
    (F : Finset (Fin n)) (o : Fin n) (H : Finset (Sym2 (Fin n))) (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH2 : ∀ b c, s(b, c) ∈ E → b ∈ F → c ∉ F → pathEdges E b o ⊆ H)
    (hH3 : ∀ v ∈ F, ∃ a ∈ F, pathEdges E a o ⊆ H ∧ treeDist E U v a ≤ r)
    (t : Sym2 (Fin n) → ℝ) (ht : Admissible d E F o lam r t) :
    ∃ t', Admissible d E F o lam r t' ∧
      (∑ e ∈ E, (if e ∈ insideEdges E F ∧ e ∉ H then DoublingMST.edgeCost d e else 0))
        + (1 - 1 / lam) * ∑ e ∈ E ∩ H, t e
        - (∑ e ∈ E, (if e ∈ insideEdges E F then DoublingMST.edgeCost d e - U e else 0)
          + ∑ p ∈ crossPairsR E F o, (DoublingMST.edgeCost d s(p.1, p.2) - U s(p.1, p.2)))
        ≤ ∑ e ∈ E, t' e := by
  obtain ⟨htsupp, htw, _htdom, htout, htdep⟩ := ht
  set w := DoublingMST.edgeCost d with hw
  set I := insideEdges E F with hI
  set κ := 1 - 1 / lam with hκ
  have hlam0 : 0 < lam := by linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg, div_le_one hlam0]; exact hlam
  have hκ1 : κ ≤ 1 := by
    rw [hκ]; have : 0 ≤ 1 / lam := by positivity
    linarith
  have hIE : ∀ {e}, e ∈ I → e ∈ E := fun he => insideEdges_subset E F he
  have ht0 : ∀ e, 0 ≤ t e := by
    intro e
    by_cases he : e ∈ I
    · exact (htw e (hIE he)).1
    · rw [htsupp e he]

  let c : Sym2 (Fin n) → ℝ := fun e => if e ∈ I then min (t e) (U e) else 0
  have hc0 : ∀ e, 0 ≤ c e := by
    intro e; simp only [c]; split_ifs with he
    · exact le_min (ht0 e) (hU e (hIE he)).1
    · exact le_rfl
  have hct : ∀ e, c e ≤ t e := by
    intro e; simp only [c]; split_ifs with he
    · exact min_le_left _ _
    · exact ht0 e
  have hcU : ∀ e ∈ I, c e ≤ U e := by
    intro e he; simp only [c, if_pos he]; exact min_le_right _ _

  obtain ⟨s, hs0, hsc, hsK, hcost⟩ := correct_all c hc0 (fun p => pathEdges E p.1 o)
    (fun p => U s(p.1, p.2)) (crossPairsR E F o)
    (fun p hp => (hU _ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).1)

  let t' : Sym2 (Fin n) → ℝ := fun e => if e ∈ I then (if e ∈ H then κ * s e else U e) else 0
  have ht'0 : ∀ e, 0 ≤ t' e := by
    intro e; simp only [t']; split_ifs with h1 h2
    · exact mul_nonneg hκ0 (hs0 e)
    · exact (hU e (hIE h1)).1
    · exact le_rfl
  have ht'U : ∀ e ∈ E, t' e ≤ U e := by
    intro e heE; simp only [t']; split_ifs with h1 h2
    · calc κ * s e ≤ s e := mul_le_of_le_one_left (hs0 e) hκ1
        _ ≤ c e := hsc e
        _ ≤ U e := hcU e h1
    · exact le_rfl
    · exact (hU e heE).1
  have ht's : ∀ e ∈ H, t' e ≤ s e := by
    intro e heH; simp only [t']; split_ifs with h1
    · exact mul_le_of_le_one_left (hs0 e) hκ1
    · exact hs0 e
  have ht't : ∀ e ∈ H, t' e ≤ κ * t e := by
    intro e heH; simp only [t']; split_ifs with h1
    · exact mul_le_mul_of_nonneg_left ((hsc e).trans (hct e)) hκ0
    · exact mul_nonneg hκ0 (ht0 e)
  refine ⟨t', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he; exact if_neg he
  · intro e he; exact ⟨ht'0 e, (ht'U e he).trans (hU e he).2⟩
  · intro u _ v _
    exact (treeDist_mono E ht'U u v).trans (hUd u v)
  ·
    intro v hv x hx
    obtain ⟨b, c', hb, hc', hbcE, hineq⟩ := exit_bound hT F hv hx U (fun e he => (hU e he).1)
    have h1 := treeDist_triangle E t' (fun e _ => ht'0 e) v b o
    have h2 := treeDist_mono E ht'U v b
    have h3 : treeDist E t' b o ≤ U s(b, c') := by
      by_cases hbo : b = o
      · rw [hbo, treeDist_self]; rw [hbo] at hbcE; exact (hU _ hbcE).1
      have hmem : (b, c') ∈ crossPairsR E F o :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbcE, hb, hc'⟩, hbo⟩
      refine le_trans ?_ (hsK (b, c') hmem)
      exact Finset.sum_le_sum (fun e he => ht's e (hH2 b c' hbcE hb hc' he))
    linarith [hUd v x]
  ·
    intro v hv
    obtain ⟨a, ha, haH, hva⟩ := hH3 v hv
    have h1 := treeDist_triangle E t' (fun e _ => ht'0 e) v a o
    have h2 := treeDist_mono E ht'U v a
    have h3 : treeDist E t' a o ≤ κ * treeDist E t a o := by
      unfold treeDist; rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun e he => ht't e (haH he))
    have h4 : κ * treeDist E t a o ≤ κ * (lam * r) := mul_le_mul_of_nonneg_left (htdep a ha) hκ0
    have h5 : κ * (lam * r) = lam * r - r := by
      rw [hκ]; field_simp
    linarith
  ·
    have hcross : ∑ e, (c e - s e) ≤
        ∑ p ∈ crossPairsR E F o, (w s(p.1, p.2) - U s(p.1, p.2)) := by
      refine hcost.trans (Finset.sum_le_sum (fun p hp => ?_))
      obtain ⟨-, hpE, hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      refine max_le (sub_nonneg.mpr (hU _ hpE).2) ?_
      have h1 : ∑ e ∈ pathEdges E p.1 o, c e ≤ treeDist E t p.1 o :=
        Finset.sum_le_sum (fun e _ => hct e)
      have h2 := htout p.1 hp1 p.2 hp2
      have h3 : w s(p.1, p.2) = d p.1 p.2 := edgeCost_mk d hsymm _ _
      linarith
    have hEH : ∑ e ∈ E ∩ H, t e = ∑ e ∈ E, (if e ∈ H then t e else 0) := by
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    have hcs : ∑ e ∈ E, (if e ∈ H then c e - s e else 0) ≤ ∑ e, (c e - s e) := by
      refine (Finset.sum_le_sum (fun e _ => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun e _ _ => sub_nonneg.mpr (hsc e)))
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.mpr (hsc e)
    have hper : ∀ e ∈ E, (if e ∈ I ∧ e ∉ H then w e else 0) + κ * (if e ∈ H then t e else 0)
        - (if e ∈ I then w e - U e else 0) - (if e ∈ H then c e - s e else 0) ≤ t' e := by
      intro e heE
      have hsce := hsc e
      have hs0e := hs0 e
      by_cases hIe : e ∈ I
      · have hce : c e = min (t e) (U e) := by simp only [c, if_pos hIe]
        have htw' := htw e heE
        have hUe := hU e heE
        by_cases hHe : e ∈ H
        · have ht'e : t' e = κ * s e := by simp only [t', if_pos hIe, if_pos hHe]
          have p1 : κ * (t e - c e) ≤ t e - c e :=
            mul_le_of_le_one_left (by rw [hce]; exact sub_nonneg.mpr (min_le_left _ _)) hκ1
          have p2 : 0 ≤ (1 - κ) * (c e - s e) := mul_nonneg (by linarith) (by linarith)
          have p3 : t e - c e ≤ w e - U e := by
            rw [hce]; rcases min_choice (t e) (U e) with h | h <;> rw [h] <;> linarith
          simp only [hIe, hHe, not_true_eq_false, and_false, if_false, if_true]
          rw [ht'e]; nlinarith
        · have ht'e : t' e = U e := by simp only [t', if_pos hIe, if_neg hHe]
          simp only [hIe, hHe, not_false_eq_true, and_self, if_false, if_true]
          rw [ht'e]; linarith
      · have ht'e : t' e = 0 := by simp only [t', if_neg hIe]
        have hce : c e = 0 := by simp only [c, if_neg hIe]
        have hte : t e = 0 := htsupp e hIe
        simp only [hIe, false_and, if_false, ht'e, hce, hte]
        split_ifs <;> linarith
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      at hsum
    rw [hEH]
    linarith

lemma crossPairsR_injOn (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (crossPairsR E F o) :=
  (crossPairs_injOn E F).mono (fun _ hp => (Finset.mem_filter.mp hp).1)

lemma charge_le_two_R {ι : Type*} [Fintype ι] (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun j k => Disjoint ((F j).erase (o j)) ((F k).erase (o k)))
    (E : Finset (Sym2 (Fin n))) (a b : Fin n) (hab : a ≠ b) :
    ∑ j, ((if s(a, b) ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
      (if s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0)) ≤ 2 := by
  have key : ∀ j, (if s(a, b) ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
      (if s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0) ≤
      (if a ∈ (F j).erase (o j) then 1 else 0) + (if b ∈ (F j).erase (o j) then 1 else 0) := by
    intro j
    by_cases h1 : s(a, b) ∈ insideEdges E (F j)
    · have hz := (Finset.mem_filter.mp h1).2
      have ha : a ∈ F j := hz a (Sym2.mem_mk_left a b)
      have hb : b ∈ F j := hz b (Sym2.mem_mk_right a b)
      have h2 : s(a, b) ∉ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) := by
        intro hm
        obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hm
        obtain ⟨-, -, -, hp2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact hp2 (hz p.2 (hpe ▸ Sym2.mem_mk_right p.1 p.2))
      rw [if_pos h1, if_neg h2]
      by_cases hao : a = o j
      · have hbo : b ≠ o j := fun h => hab (hao.trans h.symm)
        rw [if_pos (Finset.mem_erase.mpr ⟨hbo, hb⟩)]
        split_ifs <;> norm_num
      · rw [if_pos (Finset.mem_erase.mpr ⟨hao, ha⟩)]
        split_ifs <;> norm_num
    · rw [if_neg h1]
      by_cases h2 : s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2))
      · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h2
        obtain ⟨hp0, hpo⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, -, hp1, -⟩ := Finset.mem_filter.mp hp0
        have hmem : p.1 ∈ s(a, b) := hpe ▸ Sym2.mem_mk_left p.1 p.2
        rw [if_pos h2]
        rcases Sym2.mem_iff.mp hmem with h | h
        · have haF : a ∈ (F j).erase (o j) := by
            rw [← h]; exact Finset.mem_erase.mpr ⟨hpo, hp1⟩
          rw [if_pos haF]; split_ifs <;> norm_num
        · have hbF : b ∈ (F j).erase (o j) := by
            rw [← h]; exact Finset.mem_erase.mpr ⟨hpo, hp1⟩
          rw [if_pos hbF]; split_ifs <;> norm_num
      · rw [if_neg h2]; split_ifs <;> norm_num
  calc _ ≤ ∑ j, ((if a ∈ (F j).erase (o j) then (1 : ℝ) else 0) +
          (if b ∈ (F j).erase (o j) then 1 else 0)) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = ∑ j, (if a ∈ (F j).erase (o j) then (1 : ℝ) else 0) +
          ∑ j, (if b ∈ (F j).erase (o j) then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (sum_indicator_le_one (fun j => (F j).erase (o j)) hF a)
          (sum_indicator_le_one (fun j => (F j).erase (o j)) hF b)
    _ = 2 := by norm_num

theorem claim_8_13_shared {ι : Type*} [Fintype ι] (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (E : Finset (Sym2 (Fin n))) (hT : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsTree)
    (hloop : ∀ a, s(a, a) ∉ E)
    (U : Sym2 (Fin n) → ℝ) (hU : ∀ e ∈ E, 0 ≤ U e ∧ U e ≤ DoublingMST.edgeCost d e)
    (hUd : ∀ u v, treeDist E U u v ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun j k => Disjoint ((F j).erase (o j)) ((F k).erase (o k)))
    (H : Finset (Sym2 (Fin n))) (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH1 : ∀ e ∈ E, e ∉ H → ∃ j, ∀ z ∈ e, z ∈ F j)
    (hH2 : ∀ j b c, s(b, c) ∈ E → b ∈ F j → c ∉ F j → pathEdges E b (o j) ⊆ H)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, pathEdges E a (o j) ⊆ H ∧ treeDist E U v a ≤ r)
    (t : ι → Sym2 (Fin n) → ℝ) (ht : ∀ j, Admissible d E (F j) (o j) lam r (t j))
    (hopt : ∀ j t', Admissible d E (F j) (o j) lam r t' → ∑ e ∈ E, t' e ≤ ∑ e ∈ E, t j e) :
    ∑ e ∈ E \ H, DoublingMST.edgeCost d e + (1 - 1 / lam) * ∑ j, ∑ e ∈ E ∩ H, t j e
      - 2 * ∑ e ∈ E, (DoublingMST.edgeCost d e - U e)
      ≤ ∑ j, ∑ e ∈ E, t j e := by
  set w := DoublingMST.edgeCost d with hw
  choose t' ht'adm ht'bd using fun j =>
    fragment_bound_R d hsymm E hT U hU hUd (F j) (o j) H lam r hlam (hH2 j) (hH3 j) (t j) (ht j)
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (ht'bd j).trans (hopt j _ (ht'adm j)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hw0 : ∀ e ∈ E, 0 ≤ w e := fun e he => (hU e he).1.trans (hU e he).2
  have hg0 : ∀ e ∈ E, 0 ≤ w e - U e := fun e he => sub_nonneg.mpr (hU e he).2
  have hA : ∑ e ∈ E \ H, w e ≤
      ∑ j, ∑ e ∈ E, (if e ∈ insideEdges E (F j) ∧ e ∉ H then w e else 0) := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_le_sum (fun e he => ?_)
    by_cases hH : e ∈ H
    · rw [if_neg (not_not.mpr hH)]
      exact Finset.sum_nonneg (fun j _ => ite_nonneg (hw0 e he) le_rfl)
    · rw [if_pos hH]
      obtain ⟨j0, hj0⟩ := hH1 e he hH
      have hin : e ∈ insideEdges E (F j0) := Finset.mem_filter.mpr ⟨he, hj0⟩
      have := Finset.single_le_sum (f := fun j => if e ∈ insideEdges E (F j) ∧ e ∉ H then w e else 0)
        (fun j _ => ite_nonneg (hw0 e he) le_rfl) (Finset.mem_univ j0)
      refine le_trans (le_of_eq ?_) this
      simp only [hin, hH, not_false_eq_true, and_self, if_true]
  have hC : ∑ j, (∑ e ∈ E, (if e ∈ insideEdges E (F j) then w e - U e else 0)
      + ∑ p ∈ crossPairsR E (F j) (o j), (w s(p.1, p.2) - U s(p.1, p.2))) ≤
        2 * ∑ e ∈ E, (w e - U e) := by
    have hCj : ∀ j, ∑ e ∈ E, (if e ∈ insideEdges E (F j) then w e - U e else 0)
        + ∑ p ∈ crossPairsR E (F j) (o j), (w s(p.1, p.2) - U s(p.1, p.2)) =
        ∑ e ∈ E, ((if e ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
          (if e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0)) *
            (w e - U e) := by
      intro j
      have himg : (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) ⊆ E := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hsimg : ∑ e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)), (w e - U e) =
          ∑ e ∈ E, (if e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2))
            then w e - U e else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr himg]
      rw [← Finset.sum_image (f := fun e => w e - U e) (crossPairsR_injOn E (F j) (o j)), hsimg,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    simp_rw [hCj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 e he)
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by rintro rfl; exact hloop a he
      exact charge_le_two_R F o hF E a b hab
  linarith

end MTSPS8C

end ASM49


section ASM50
-- from Solutions.S8.R2_C814

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPR2
open MetricTSPSublinear MTSP814E MTSP814E.RTree MTSP811E

section GenF
variable {V ι : Type*} [Fintype V] [Fintype ι] {T T' : RTree V} {F : ι → Finset V} {o : ι → V}
  {H : Finset V}

lemma mem_H_of_exit_R (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x)
    (hlink' : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x))
    (hH2 : ∀ j z, z ≠ T.root → z ∉ F j → T.par z ∈ F j → ∀ y ∈ T'.up (o j) (T.par z), y ∈ H)
    {i : ι} {y v : V} (hy : y ∈ F i) (hyo : y ≠ o i) (hag : T'.par y = T.par y)
    (hv : v ∉ (F i).erase (o i)) (h : T.IsAnc y v) : y ∈ H := by
  by_cases hvo : v = o i
  · subst hvo
    exact absurd h (not_isAnc_root_of_agree (hFpar' i) (hFo' i) (hlink' i) hy hyo hag)
  have hvF : v ∉ F i := fun h' => hv (Finset.mem_erase.mpr ⟨hvo, h'⟩)
  obtain ⟨z, -, hzF, hpz, hyz⟩ := first_entry (F i) hy hvF h
  have hzr : z ≠ T.root := by intro e; rw [e, T.par_root] at hpz; rw [e] at hzF; exact hzF hpz
  exact hH2 i z hzr hzF hpz y (mem_up'_of_agree (hFpar' i) (hFo' i) (hlink' i) hy hyo hag hpz hyz)

lemma path_through_att_R (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x)
    (hlink' : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x))
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hdis : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ≠ T.par x → x ∈ H)
    (hH2 : ∀ j z, z ≠ T.root → z ∉ F j → T.par z ∈ F j → ∀ y ∈ T'.up (o j) (T.par z), y ∈ H)
    {j j' : ι} (hjj : j ≠ j')
    {u v : V} (hu : u ∈ (F j).erase (o j)) (hv : v ∈ (F j').erase (o j')) (m : V → ℕ) :
    ∑ y ∈ T.up (T.att H u) u, m y + T.dist m v (T.att H u) ≤ T.dist m u v := by
  set a := T.att H u
  have hau : T.IsAnc a u := att_isAnc H u
  have key : ∀ y ∈ T.up a u, y ∉ T.anc v := by
    intro y hy hyv
    have hyH := not_mem_of_mem_up_att hy
    obtain ⟨hyroot, hyu, -⟩ := mem_up.mp hy
    obtain ⟨i, hyi, hyo⟩ := hH1 y hyroot hyH
    have hag : T'.par y = T.par y := by by_contra h; exact hyH (hdis i y hyi hyo h)
    by_cases hui : u ∈ (F i).erase (o i)
    · have hij : i = j := by
        by_contra h; exact Finset.disjoint_left.mp (hF h) hui hu
      have hvi : v ∉ (F i).erase (o i) := by
        rw [hij]; exact fun h => Finset.disjoint_left.mp (hF hjj) h hv
      exact hyH (mem_H_of_exit_R hFpar' hFo' hlink' hH2 hyi hyo hag hvi (mem_anc.mp hyv).2)
    · exact hyH (mem_H_of_exit_R hFpar' hFo' hlink' hH2 hyi hyo hag hui hyu)
  unfold RTree.dist
  have hdisj : Disjoint (T.up a u) (symmDiff (T.anc v) (T.anc a)) := by
    rw [Finset.disjoint_left]; intro y hy hy'
    rw [Finset.mem_symmDiff] at hy'
    rcases hy' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact key y hy h1
    · exact (Finset.mem_sdiff.mp hy).2 h1
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  rw [Finset.mem_symmDiff]
  rcases Finset.mem_union.mp hy with hy | hy
  · left; exact ⟨(Finset.mem_sdiff.mp hy).1, key y hy⟩
  · rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h1, fun h => key y (Finset.mem_sdiff.mpr ⟨h, h2⟩) h1⟩
    · left; exact ⟨anc_mono hau h1, h2⟩

lemma att_not_mem_R (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hdis : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ≠ T.par x → x ∈ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T'.par x = o i → x ∈ H)
    {j j' : ι} (hjj : j ≠ j') {u : V} (hu : u ∈ (F j).erase (o j)) :
    T.att H u ∉ (F j').erase (o j') := by
  intro ha
  set a := T.att H u
  set G := (F j).erase (o j)
  have haG : a ∉ G := fun h => Finset.disjoint_left.mp (hF hjj) h ha
  obtain ⟨z, hzu, hzG, hpz, hapz⟩ := first_entry (T := T) (y := a) (v := u) (Finset.univ \ G)
    (by simp [Finset.mem_sdiff, haG]) (by simp [hu]) (att_isAnc H u)
  have hzG' : z ∈ G := by simpa using hzG
  have hpG : T.par z ∉ G := by simpa using hpz
  obtain ⟨hzo, hzF⟩ := Finset.mem_erase.mp hzG'
  have hzr : z ≠ T.root := by intro e; apply hpG; rw [e, T.par_root]; rw [e] at hzG'; exact hzG'
  have hzup : z ∈ T.up a u := mem_up.mpr ⟨hzr, hzu, fun h =>
    hzr (eq_root_of_isAnc_par (isAnc_trans h hapz))⟩
  have hzH := not_mem_of_mem_up_att hzup
  have hag : T'.par z = T.par z := by by_contra h; exact hzH (hdis j z hzF hzo h)
  have hpF : T.par z ∈ F j := hag ▸ hFpar' j z hzF hzo
  have hpo : T.par z = o j := by
    by_contra h; exact hpG (Finset.mem_erase.mpr ⟨h, hpF⟩)

  obtain ⟨i, hij, hoi⟩ : ∃ i, i ≠ j ∧ o j ∈ (F i).erase (o i) := by
    by_cases hpa : T.par z = a
    · exact ⟨j', Ne.symm hjj, hpo ▸ hpa ▸ ha⟩
    · have hpr : T.par z ≠ T.root := by
        intro e; apply hpa; rw [e]; exact (eq_root_of_isAnc_root (e ▸ hapz)).symm
      have hpup : T.par z ∈ T.up a u := mem_up.mpr ⟨hpr, isAnc_trans (isAnc_par z) hzu, fun h =>
        hpa (isAnc_antisymm h hapz)⟩
      obtain ⟨i, hpi, hpoi⟩ := hH1 _ hpr (not_mem_of_mem_up_att hpup)
      refine ⟨i, ?_, hpo ▸ Finset.mem_erase.mpr ⟨hpoi, hpi⟩⟩
      rintro rfl; exact hpoi hpo
  exact hzH (hHroot j i (Ne.symm hij) hoi z hzF hzo (hag.trans hpo))

lemma D1_count (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x) (N c : ι → V → ℕ) (hc : ∀ j x, c j x ≤ N j x)
    (j : ι) : ((segsOf (N j)).filter fun p => InD1 T' F o N c (j, p)).card ≤ ∑ x, (N j x - c j x) := by
  have hU : ((segsOf (N j)).filter fun p => InD1 T' F o N c (j, p)).card ≤
      ∑ x ∈ (F j).biUnion (T'.up (o j)), (N j x - c j x) := by
    convert union_bound (T := T') (o j) (F j) (hFo' j) (N j) (c j) (hc j) using 3
    exact Iff.rfl
  exact hU.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

lemma D2_count (N : ι → V → ℕ) (m : V → ℕ) (j : ι) :
    ((segsOf (N j)).filter fun p => InD2 T H F N m (j, p)).card ≤
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ H ∧ x ≠ T.root), (N j x - min (N j x) (m x)) := by
  set Y := Finset.univ.filter (fun x => x ∉ H ∧ x ≠ T.root) with hY
  set Dr : V → Finset (V × ℕ) := fun r => (segsOf (N j)).filter fun p =>
    ∃ u ∈ (F j).filter (fun u => T.att H u = r), p.1 ∈ T.up r u ∧
      ∑ y ∈ T.up r u, (fun x => min (N j x) (m x)) y < T.segIdx (N j) u p.1 p.2 with hDr
  have hsub : ((segsOf (N j)).filter fun p => InD2 T H F N m (j, p)) ⊆ Finset.univ.biUnion Dr := by
    intro p hp
    obtain ⟨hp1, u, hu, hxu, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨T.att H u, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp1, u, Finset.mem_filter.mpr ⟨hu, rfl⟩, hxu, hlt⟩⟩
  have hr : ∀ r, (Dr r).card ≤
      ∑ x ∈ Y.filter (fun x => T.att H x = r), (N j x - min (N j x) (m x)) := by
    intro r
    refine (union_bound r ((F j).filter (fun u => T.att H u = r)) (fun u hu => ?_) (N j)
      (fun x => min (N j x) (m x)) (fun x => min_le_left _ _)).trans ?_
    · rw [← (Finset.mem_filter.mp hu).2]; exact att_isAnc H u
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨-, hur⟩ := Finset.mem_filter.mp hu
    subst hur
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      not_mem_of_mem_up_att hxu, (mem_up.mp hxu).1⟩, ?_⟩
    obtain ⟨hrx, -, -, hxu'⟩ := isAnc_of_mem_up (att_isAnc H u) hxu
    exact att_unique hrx (att_mem H u) (fun y hy => not_mem_of_mem_up_att (up_mono _ hxu' hy))
  have hfib : ∑ r, ∑ x ∈ Y.filter (fun x => T.att H x = r), (N j x - min (N j x) (m x)) =
      ∑ x ∈ Y, (N j x - min (N j x) (m x)) := Finset.sum_fiberwise _ _ _
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum fun r _ => hr r).trans hfib.le)

end GenF

section Fin
variable {n : ℕ}

noncomputable def mE (T : RTree (Fin n)) (m : Fin n → ℕ) (e : Sym2 (Fin n)) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ≠ T.root ∧ edgeOf T x = e), m x

lemma mE_edgeOf {T : RTree (Fin n)} (m : Fin n → ℕ) {x : Fin n} (hx : x ≠ T.root) :
    mE T m (edgeOf T x) = m x := by
  unfold mE
  rw [show Finset.univ.filter (fun y => y ≠ T.root ∧ edgeOf T y = edgeOf T x) = {x} by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact edgeOf_injective h
    · rintro rfl; exact ⟨hx, rfl⟩]
  simp

lemma dist_eq_treeDist (T : RTree (Fin n)) (m : Fin n → ℕ) (u v : Fin n) :
    (T.dist m u v : ℝ) = treeDist (edges T) (fun e => (mE T m e : ℝ)) u v := by
  rw [treeDist_eq]
  unfold RTree.dist
  rw [Nat.cast_sum]
  have : ∀ x ∈ symmDiff (T.anc u) (T.anc v), ((mE T m (edgeOf T x) : ℕ) : ℝ) = (m x : ℝ) :=
    fun x hx => by rw [mE_edgeOf m (mem_symmDiff_ne_root hx)]
  rw [Finset.sum_congr rfl this]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  congr <;> exact Subsingleton.elim _ _

lemma mE_le {T : RTree (Fin n)} (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    {σ : ℝ} {m : Fin n → ℕ} (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    {e : Sym2 (Fin n)} (he : e ∈ edges T) : σ * (mE T m e : ℝ) ≤ DoublingMST.edgeCost d e := by
  obtain ⟨y, hy, rfl⟩ := mem_edges.mp he
  rw [mE_edgeOf m hy, edgeCost_edgeOf d hsymm]; exact hUw y hy

lemma exit_le_R {T T' : RTree (Fin n)} {F : Finset (Fin n)} {o : Fin n}
    (hFpar' : ∀ x ∈ F, x ≠ o → T'.par x ∈ F) (hFo' : ∀ x ∈ F, T'.IsAnc o x)
    (hlink : ∀ x ∈ F, x ≠ o → s(x, T'.par x) ∈ edges T) (ho : o ∈ F)
    (m c : Fin n → ℕ) (hcm : ∀ x ∈ F, x ≠ o → c x ≤ mE T m (edgeOf T' x))
    (hcb : ∀ p ∈ MTSPS8C.crossPairsR (edges T) F o, ∑ y ∈ T'.up o p.1, c y ≤ mE T m s(p.1, p.2))
    {v x : Fin n} (hv : v ∈ F) (hx : x ∉ F.erase o) :
    (∑ y ∈ T'.up o v, c y : ℕ) ≤ T.dist m v x := by
  set f : Sym2 (Fin n) → ℝ := fun e => (mE T m e : ℝ) with hf
  have hf0 : ∀ e ∈ edges T, 0 ≤ f e := fun e _ => Nat.cast_nonneg _
  have hfrag : ∀ a ∈ F, ∀ b ∈ F,
      ((∑ y ∈ symmDiff (T'.anc a) (T'.anc b), c y : ℕ) : ℝ) ≤ treeDist (edges T) f a b := by
    intro a ha b hb
    rw [treeDist_eq, ← sum_transport hFpar' hFo' hlink f ha hb, Nat.cast_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy' := symmDiff_anc_sub (hFo' a ha) (hFo' b hb) hy
    obtain ⟨hyF, hyo⟩ : y ∈ F ∧ y ≠ o := by
      rcases Finset.mem_union.mp hy' with h | h
      · exact up_sub F hFpar' hFo' ha y h
      · exact up_sub F hFpar' hFo' hb y h
    show (c y : ℝ) ≤ (mE T m (edgeOf T' y) : ℝ)
    exact_mod_cast hcm y hyF hyo
  suffices h : ((∑ y ∈ T'.up o v, c y : ℕ) : ℝ) ≤ (T.dist m v x : ℝ) by exact_mod_cast h
  rw [dist_eq_treeDist]
  by_cases hxo : x = o
  · subst hxo
    have := hfrag v hv x ho
    rwa [symmDiff_up' hFpar' hFo' hlink hv] at this
  have hxF : x ∉ F := fun h => hx (Finset.mem_erase.mpr ⟨hxo, h⟩)
  obtain ⟨b, c', hb, hc', hE, hineq⟩ := MTSP813.exit_bound (isTree_edges T) F hv hxF f hf0
  have hsplit : ∑ y ∈ T'.up o v, c y ≤
      ∑ y ∈ symmDiff (T'.anc v) (T'.anc b), c y + ∑ y ∈ T'.up o b, c y := by
    have hsub : T'.up o v ⊆ symmDiff (T'.anc v) (T'.anc b) ∪ T'.up o b := by
      intro y hy
      rw [mem_up] at hy
      rw [Finset.mem_union, Finset.mem_symmDiff, mem_anc, mem_anc, mem_up]
      by_cases hyb : T'.IsAnc y b
      · right; exact ⟨hy.1, hyb, hy.2.2⟩
      · left; left; exact ⟨⟨hy.1, hy.2.1⟩, fun h => hyb h.2⟩
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    have := Finset.sum_union_inter (s₁ := symmDiff (T'.anc v) (T'.anc b)) (s₂ := T'.up o b) (f := c)
    omega
  have hbo : ((∑ y ∈ T'.up o b, c y : ℕ) : ℝ) ≤ f s(b, c') := by
    by_cases hbo : b = o
    · subst hbo; rw [up_self]; simp [hf]
    · show ((∑ y ∈ T'.up o b, c y : ℕ) : ℝ) ≤ (mE T m s(b, c') : ℝ)
      exact_mod_cast hcb (b, c') (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hE, hb, hc'⟩, hbo⟩)
  have h1 := hfrag v hv b hb
  have h2 : ((∑ y ∈ T'.up o v, c y : ℕ) : ℝ) ≤
      ((∑ y ∈ symmDiff (T'.anc v) (T'.anc b), c y : ℕ) : ℝ) + ((∑ y ∈ T'.up o b, c y : ℕ) : ℝ) := by
    exact_mod_cast hsplit
  linarith

noncomputable def coverR {ι : Type*} (T T' : RTree (Fin n)) (H : Finset (Fin n)) (F : ι → Finset (Fin n))
    (o : ι → Fin n) (N c : ι → Fin n → ℕ) (m : Fin n → ℕ) (s : ι × Fin n × ℕ) : ℝ :=
  if InD1 T' F o N c s ∨ InD2 T H F N m s then 1 else if s.2.1 ∈ H then 1 / 2 else 0

theorem claim_8_14_R2 {ι : Type*} [Fintype ι] (T T' : RTree (Fin n)) (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x)
    (hlink : ∀ j, ∀ x ∈ F j, x ≠ o j → s(x, T'.par x) ∈ edges T)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hdis : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ≠ T.par x → x ∈ H)
    (hH2 : ∀ j b c, s(b, c) ∈ edges T → b ∈ F j → c ∉ F j → ∀ y ∈ T'.up (o j) b, y ∈ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T'.par x = o i → x ∈ H)
    (N : ι → Fin n → ℕ) (hN0 : ∀ j x, (x ∈ F j → x = o j) → N j x = 0)
    (htw : ∀ j, ∀ x ∈ F j, x ≠ o j → σ * N j x ≤ d x (T'.par x))
    (hadm : ∀ j, ∀ v ∈ F j, ∀ x ∉ F j, σ * ((∑ y ∈ T'.up (o j) v, N j y : ℕ) : ℝ) ≤ d v x) :
    ∃ y : ι × Fin n × ℕ → ℝ, (∀ s, 0 ≤ y s ∧ y s ≤ 1) ∧
      (∀ s ∈ allSegs N, ∀ s' ∈ allSegs N, Conflict T' d σ F o N s s' → 1 ≤ y s + y s') ∧
      σ * ∑ s ∈ allSegs N, y s ≤
        (∑ j, ∑ x ∈ H, σ * N j x) / 2 + 3 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x) := by
  have hlink' : ∀ j, ∀ x ∈ F j, x ≠ o j →
      T.par x = T'.par x ∨ (T'.par x ≠ T.root ∧ T.par (T'.par x) = x) :=
    fun j => link' (hFpar' j) (hFo' j) (hlink j)
  have hH2g : ∀ j z, z ≠ T.root → z ∉ F j → T.par z ∈ F j → ∀ y ∈ T'.up (o j) (T.par z), y ∈ H := by
    intro j z hz hzF hpz
    refine hH2 j (T.par z) z ?_ hpz hzF
    have := edgeOf_mem (T := T) hz; unfold edgeOf at this; rwa [Sym2.eq_swap] at this
  set E := edges T with hEdef
  set w : Sym2 (Fin n) → ℝ := DoublingMST.edgeCost d with hw
  set U : Sym2 (Fin n) → ℝ := fun e => σ * (mE T m e : ℝ) with hU
  set g : Fin n → ℝ := fun x => d x (T.par x) - σ * m x with hg
  set G := ∑ x ∈ Finset.univ.erase T.root, g x with hG
  have hg0 : ∀ x ∈ Finset.univ.erase T.root, 0 ≤ g x := fun x hx => by
    simp only [hg]; linarith [hUw x (Finset.ne_of_mem_erase hx)]
  have hwU : ∀ e ∈ E, 0 ≤ w e - U e := fun e he => sub_nonneg.mpr (mE_le d hsymm hUw he)
  have hEG : ∑ e ∈ E, (w e - U e) = G := by
    rw [hEdef, sum_edges]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hw, hU, hg]
    rw [edgeCost_edgeOf d hsymm, mE_edgeOf m (Finset.ne_of_mem_erase hx)]
  have hloop : ∀ a, s(a, a) ∉ E := by
    intro a ha
    obtain ⟨x, hx, hxe⟩ := mem_edges.mp ha
    rcases Sym2.eq_iff.mp hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact par_ne_self hx (h2.trans h1.symm)
    · exact par_ne_self hx (h2.trans h1.symm)
  set m' : Fin n → ℕ := fun y => mE T m (edgeOf T' y) with hm'
  set K : ι → Finset (Fin n × Fin n) := fun j => MTSPS8C.crossPairsR E (F j) (o j) with hK
  have hcex : ∀ j, ∃ c : Fin n → ℕ, (∀ x, c x ≤ min (N j x) (m' x)) ∧
      (∀ p ∈ K j, ∑ y ∈ T'.up (o j) p.1, c y ≤ mE T m s(p.1, p.2)) ∧
      ∑ x, min (N j x) (m' x) ≤
        ∑ x, c x + ∑ p ∈ K j, (∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) - mE T m s(p.1, p.2)) :=
    fun j => correct_all_nat (fun x => min (N j x) (m' x)) (fun p : Fin n × Fin n => T'.up (o j) p.1)
      (fun p => mE T m s(p.1, p.2)) (K j)
  choose c hcle hcb hccost using hcex

  have hinside : ∀ j, ∀ x ∈ F j, x ≠ o j → edgeOf T' x ∈ MTSP813.insideEdges E (F j) := by
    intro j x hx hxo
    refine Finset.mem_filter.mpr ⟨hlink j x hx hxo, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hFpar' j x hx hxo
  have r1 : ∀ j, σ * ((∑ x, (N j x - min (N j x) (m' x)) : ℕ) : ℝ) ≤
      ∑ e ∈ E, (if e ∈ MTSP813.insideEdges E (F j) then w e - U e else 0) := by
    intro j
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ ((F j).erase (o j)))]
    · calc ∑ x ∈ (F j).erase (o j), σ * ((N j x - min (N j x) (m' x) : ℕ) : ℝ)
          ≤ ∑ x ∈ (F j).erase (o j), (w (edgeOf T' x) - U (edgeOf T' x)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hx
            have hwx : w (edgeOf T' x) = d x (T'.par x) := MTSP813.edgeCost_mk d hsymm _ _
            have hm2 : σ * (m' x : ℝ) ≤ d x (T'.par x) := by
              have := mE_le d hsymm hUw (hlink j x hxF hxo)
              rwa [MTSP813.edgeCost_mk d hsymm] at this
            rw [hwx]
            exact clamp_le _ _ (htw j x hxF hxo) hm2
        _ = ∑ e ∈ ((F j).erase (o j)).image (edgeOf T'), (w e - U e) :=
            (Finset.sum_image (f := fun e => w e - U e) fun a _ b _ h => edgeOf_injective h).symm
        _ ≤ ∑ e ∈ MTSP813.insideEdges E (F j), (w e - U e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
              obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hx
              exact hinside j x hxF hxo) (fun e he _ => hwU e (MTSP813.insideEdges_subset _ _ he))
        _ = _ := by
            rw [MTSP813.insideEdges, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [Finset.mem_filter, he, true_and]
    · intro x _ hx
      have : N j x = 0 := hN0 j x (fun hxF => by
        by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, hxF⟩))
      simp [this]

  have r2 : ∀ j, σ * ((∑ p ∈ K j, (∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) - mE T m s(p.1, p.2)) : ℕ) : ℝ)
      ≤ ∑ p ∈ K j, (w s(p.1, p.2) - U s(p.1, p.2)) := by
    intro j
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp0, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hpE, hp1, hp2⟩ := Finset.mem_filter.mp hp0
    have hwp : w s(p.1, p.2) = d p.1 p.2 := MTSP813.edgeCost_mk d hsymm _ _
    have h1 : ((∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) : ℕ) : ℝ) ≤
        ((∑ y ∈ T'.up (o j) p.1, N j y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum fun y _ => min_le_left _ _
    have h2 := hadm j p.1 hp1 p.2 hp2
    have h3 := mE_le d hsymm hUw hpE
    refine cast_sub_le _ _ ?_ h3
    rw [hwp]
    exact (mul_le_mul_of_nonneg_left h1 hσ.le).trans h2

  have hC : ∑ j, (∑ e ∈ E, (if e ∈ MTSP813.insideEdges E (F j) then w e - U e else 0)
      + ∑ p ∈ K j, (w s(p.1, p.2) - U s(p.1, p.2))) ≤ 2 * ∑ e ∈ E, (w e - U e) := by
    have hCj : ∀ j, ∑ e ∈ E, (if e ∈ MTSP813.insideEdges E (F j) then w e - U e else 0)
        + ∑ p ∈ K j, (w s(p.1, p.2) - U s(p.1, p.2)) =
        ∑ e ∈ E, ((if e ∈ MTSP813.insideEdges E (F j) then (1 : ℝ) else 0) +
          (if e ∈ (K j).image (fun p => s(p.1, p.2)) then 1 else 0)) * (w e - U e) := by
      intro j
      have himg : (K j).image (fun p => s(p.1, p.2)) ⊆ E := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hsimg : ∑ e ∈ (K j).image (fun p => s(p.1, p.2)), (w e - U e) =
          ∑ e ∈ E, (if e ∈ (K j).image (fun p => s(p.1, p.2)) then w e - U e else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr himg]
      rw [← Finset.sum_image (f := fun e => w e - U e) (MTSPS8C.crossPairsR_injOn E (F j) (o j)), hsimg,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    simp_rw [hCj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hwU e he)
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by rintro rfl; exact hloop a he
      exact MTSPS8C.charge_le_two_R F o hF E a b hab
  refine ⟨coverR T T' H F o N c m, ?_, ?_, ?_⟩
  · intro s; simp only [coverR]; split_ifs <;> norm_num
  ·
    have core : ∀ s s' : ι × Fin n × ℕ, Conflict T' d σ F o N s s' → s.2.1 ∉ H →
        ¬ InD2 T H F N m s → ¬ InD1 T' F o N c s' → False := by
      rintro ⟨j, x, k⟩ ⟨j', x', k'⟩ ⟨hne, u, hu, v, hv, hxu, hxv, hlt⟩ hxH hn2 hn1
      have hne : j ≠ j' := hne
      have hu : u ∈ F j := hu
      have hv : v ∈ F j' := hv
      have hxu : x ∈ T'.up (o j) u := hxu
      have hxv : x' ∈ T'.up (o j') v := hxv
      have hu' : u ∈ (F j).erase (o j) := Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [up_self] at hxu; simp at hxu, hu⟩
      have hv' : v ∈ (F j').erase (o j') := Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [up_self] at hxv; simp at hxv, hv⟩
      have hxH : x ∉ H := hxH
      have hlt : d u v < σ * ((T'.segIdx (N j) u x k + T'.segIdx (N j') v x' k' : ℕ) : ℝ) := hlt
      obtain ⟨hxF, hxo⟩ := up_sub (F j) (hFpar' j) (hFo' j) hu x hxu
      have hag : T'.par x = T.par x := by by_contra h; exact hxH (hdis j x hxF hxo h)
      obtain ⟨hTxu, hupeq⟩ := up_eq_of_agree_frag (hFpar' j) (hFo' j) (hlink' j) hu hag hxu
      have hseg : T'.segIdx (N j) u x k = T.segIdx (N j) u x k := by
        show ∑ y ∈ T'.up x u, N j y + k + 1 = ∑ y ∈ T.up x u, N j y + k + 1
        rw [hupeq]
      have hxroot : x ≠ T.root := agree_ne_root (hFpar' j) (hFo' j) (hlink' j) hxF hxo hag
      have hxa : x ∈ T.up (T.att H u) u := mem_up_att hHup (r := T.root)
        (mem_up.mpr ⟨hxroot, hTxu, fun h => hxroot (eq_root_of_isAnc_root h)⟩) hxH
      have h2 : T.segIdx (N j) u x k ≤ ∑ y ∈ T.up (T.att H u) u, min (N j y) (m y) := by
        by_contra h; exact hn2 ⟨u, hu, hxa, not_le.mp h⟩
      have h1 : T'.segIdx (N j') v x' k' ≤ ∑ y ∈ T'.up (o j') v, c j' y := by
        by_contra h; exact hn1 ⟨v, hv, hxv, not_le.mp h⟩
      have haF : T.att H u ∉ (F j').erase (o j') := by
        convert att_not_mem_R hFpar' (by convert hF) hH1 hdis (by convert hHroot) hne (by convert hu')
      have hexit := exit_le_R (hFpar' j') (hFo' j') (hlink j') (ho j') m (c j')
        (fun x _ _ => (hcle j' x).trans (min_le_right _ _)) (hcb j') hv haF
      have hpath := path_through_att_R hFpar' hFo' hlink' (by convert hF) hH1 hdis hH2g hne (by convert hu')
        (by convert hv') m
      have hmin : ∑ y ∈ T.up (T.att H u) u, min (N j y) (m y) ≤ ∑ y ∈ T.up (T.att H u) u, m y :=
        Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      have htot : T'.segIdx (N j) u x k + T'.segIdx (N j') v x' k' ≤ T.dist m u v := by omega
      have h3 := hUd u v
      have h4 : σ * ((T'.segIdx (N j) u x k + T'.segIdx (N j') v x' k' : ℕ) : ℝ) ≤
          σ * (T.dist m u v : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast htot) hσ.le
      linarith
    have hy0 : ∀ s, 0 ≤ coverR T T' H F o N c m s := by
      intro s; simp only [coverR]; split_ifs <;> norm_num
    intro s _ s' _ hconf
    by_cases h1 : InD1 T' F o N c s ∨ InD2 T H F N m s
    · have : coverR T T' H F o N c m s = 1 := by simp only [coverR, if_pos h1]
      linarith [hy0 s']
    by_cases h2 : InD1 T' F o N c s' ∨ InD2 T H F N m s'
    · have : coverR T T' H F o N c m s' = 1 := by simp only [coverR, if_pos h2]
      linarith [hy0 s]
    obtain ⟨h1a, h1b⟩ := not_or.mp h1
    obtain ⟨h2a, h2b⟩ := not_or.mp h2
    by_cases hH : s.2.1 ∈ H ∧ s'.2.1 ∈ H
    · have e1 : coverR T T' H F o N c m s = 1 / 2 := by simp only [coverR, if_neg h1, if_pos hH.1]
      have e2 : coverR T T' H F o N c m s' = 1 / 2 := by simp only [coverR, if_neg h2, if_pos hH.2]
      rw [e1, e2]; norm_num
    · exfalso
      rcases not_and_or.mp hH with hx | hx
      · exact core s s' hconf hx h1b h2a
      · exact core s' s (conflict_symm hsymm hconf) hx h2b h1a
  ·
    have hpt : ∀ s, coverR T T' H F o N c m s ≤ (if InD1 T' F o N c s then (1 : ℝ) else 0) +
        (if InD2 T H F N m s then (1 : ℝ) else 0) + (if s.2.1 ∈ H then (1 : ℝ) else 0) / 2 := by
      intro s
      by_cases a : InD1 T' F o N c s <;> by_cases b : InD2 T H F N m s <;> by_cases e : s.2.1 ∈ H <;>
        norm_num [coverR, a, b, e]
    have hsum : ∑ s ∈ allSegs N, coverR T T' H F o N c m s ≤
        ∑ s ∈ allSegs N, (if InD1 T' F o N c s then (1 : ℝ) else 0) +
        ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
        (∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun s _ => hpt s)

    have hD1 : σ * ∑ s ∈ allSegs N, (if InD1 T' F o N c s then (1 : ℝ) else 0) ≤ 2 * G := by
      rw [sum_allSegs, Finset.mul_sum]
      have hj : ∀ j, σ * ∑ p ∈ segsOf (N j), (if InD1 T' F o N c (j, p) then (1 : ℝ) else 0) ≤
          ∑ e ∈ E, (if e ∈ MTSP813.insideEdges E (F j) then w e - U e else 0)
            + ∑ p ∈ K j, (w s(p.1, p.2) - U s(p.1, p.2)) := by
        intro j
        rw [Finset.sum_boole]
        have hU1 := D1_count (T' := T') (F := F) (o := o) hFo' N c
          (fun j x => (hcle j x).trans (min_le_left _ _)) j
        have e1 : ∑ x, (N j x - c j x) + ∑ x, c j x = ∑ x, N j x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ =>
            Nat.sub_add_cancel ((hcle j x).trans (min_le_left _ _))
        have e2 : ∑ x, (N j x - min (N j x) (m' x)) + ∑ x, min (N j x) (m' x) = ∑ x, N j x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (min_le_left _ _)
        have hcnt : ((segsOf (N j)).filter fun p => InD1 T' F o N c (j, p)).card ≤
            ∑ x, (N j x - min (N j x) (m' x)) +
              ∑ p ∈ K j, (∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) - mE T m s(p.1, p.2)) := by
          have := hccost j
          omega
        calc σ * (((segsOf (N j)).filter fun p => InD1 T' F o N c (j, p)).card : ℝ)
            ≤ σ * ((∑ x, (N j x - min (N j x) (m' x)) +
              ∑ p ∈ K j, (∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) - mE T m s(p.1, p.2)) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) hσ.le
          _ = σ * ((∑ x, (N j x - min (N j x) (m' x)) : ℕ) : ℝ) +
              σ * ((∑ p ∈ K j, (∑ y ∈ T'.up (o j) p.1, min (N j y) (m' y) - mE T m s(p.1, p.2)) : ℕ)
                : ℝ) := by
              push_cast; ring
          _ ≤ _ := add_le_add (r1 j) (r2 j)
      rw [← hEG]
      exact (Finset.sum_le_sum fun j _ => hj j).trans hC

    have hD2 : σ * ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) ≤ G := by
      rw [sum_allSegs, Finset.mul_sum]
      set Y := Finset.univ.filter (fun x => x ∉ H ∧ x ≠ T.root) with hY
      set S : ι → Finset (Fin n) := fun j => ((F j).erase (o j)).filter (fun x => x ≠ T.root) with hS
      have hSdisj : Pairwise fun i j => Disjoint (S i) (S j) := fun i j h =>
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hF h))
      have hSsub : ∀ j, S j ⊆ Finset.univ.erase T.root := fun j x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
      have hj : ∀ j, σ * ∑ p ∈ segsOf (N j), (if InD2 T H F N m (j, p) then (1 : ℝ) else 0) ≤
          ∑ x ∈ S j, g x := by
        intro j
        rw [Finset.sum_boole]
        have hcnt := D2_count (T := T) (H := H) (F := F) N m j
        have hpt : ∀ x ∈ Y, σ * ((N j x - min (N j x) (m x) : ℕ) : ℝ) ≤ if x ∈ S j then g x else 0 := by
          intro x hx
          obtain ⟨hxH, hxr⟩ := (Finset.mem_filter.mp hx).2
          by_cases hxS : x ∈ S j
          · rw [if_pos hxS]
            obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hxS).1
            have hag : T'.par x = T.par x := by by_contra h; exact hxH (hdis j x hxF hxo h)
            have := htw j x hxF hxo
            rw [hag] at this
            exact clamp_le _ _ this (hUw x hxr)
          · rw [if_neg hxS]
            have : N j x = 0 := hN0 j x (fun hxF => by
              by_contra h; exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h, hxF⟩, hxr⟩))
            simp [this]
        calc σ * (((segsOf (N j)).filter fun p => InD2 T H F N m (j, p)).card : ℝ)
            ≤ σ * ((∑ x ∈ Y, (N j x - min (N j x) (m x)) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) hσ.le
          _ = ∑ x ∈ Y, σ * ((N j x - min (N j x) (m x) : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
          _ ≤ ∑ x ∈ Y, (if x ∈ S j then g x else 0) := Finset.sum_le_sum hpt
          _ = ∑ x ∈ Y ∩ S j, g x := Finset.sum_ite_mem _ _ _
          _ ≤ ∑ x ∈ S j, g x := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun x hx _ => hg0 x (hSsub j hx))
      exact (Finset.sum_le_sum fun j _ => hj j).trans (sum_disj_le g _ hSdisj hSsub hg0)

    have hHsum : σ * ∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0) =
        ∑ j, ∑ x ∈ H, σ * N j x := by
      rw [sum_allSegs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [segsOf, sum_segsOn, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ H)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [hx]
      · intro x _ hx
        simp [hx]
    calc σ * ∑ s ∈ allSegs N, coverR T T' H F o N c m s
        ≤ σ * (∑ s ∈ allSegs N, (if InD1 T' F o N c s then (1 : ℝ) else 0) +
          ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
          (∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2) :=
          mul_le_mul_of_nonneg_left hsum hσ.le
      _ = σ * ∑ s ∈ allSegs N, (if InD1 T' F o N c s then (1 : ℝ) else 0) +
          σ * ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
          (σ * ∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2 := by ring
      _ ≤ _ := by rw [hHsum]; linarith

end Fin

end MTSPR2

end ASM50


section ASM51
-- from Solutions.S8.R2_L811

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPR2
open MetricTSPSublinear MTSP814E MTSP814E.RTree MTSP811E

variable {n : ℕ}

lemma edgeCost_nonneg (d : Fin n → Fin n → ℝ) (hd0 : ∀ u v, 0 ≤ d u v) (e : Sym2 (Fin n)) :
    0 ≤ DoublingMST.edgeCost d e := by
  induction e using Sym2.ind with
  | h a b => exact le_min (hd0 a b) (hd0 b a)

section Adm
variable {T T' : RTree (Fin n)} {F : Finset (Fin n)} {o : Fin n}
  (hFpar' : ∀ x ∈ F, x ≠ o → T'.par x ∈ F) (hFo' : ∀ x ∈ F, T'.IsAnc o x)
  (hlink : ∀ x ∈ F, x ≠ o → s(x, T'.par x) ∈ edges T) (ho : o ∈ F)
include hFpar' hFo' hlink ho

omit ho in
lemma inside_of_frag {x : Fin n} (hx : x ∈ F) (hxo : x ≠ o) :
    edgeOf T' x ∈ MTSP813.insideEdges (edges T) F := by
  refine Finset.mem_filter.mpr ⟨hlink x hx hxo, fun z hz => ?_⟩
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx
  · exact hFpar' x hx hxo

lemma frag_of_inside {e : Sym2 (Fin n)} (he : e ∈ MTSP813.insideEdges (edges T) F) :
    ∃ y ∈ F.erase o, edgeOf T' y = e := by
  obtain ⟨heE, hin⟩ := Finset.mem_filter.mp he
  obtain ⟨x, hx, rfl⟩ := mem_edges.mp heE
  have hxF : x ∈ F := hin x (Sym2.mem_mk_left _ _)
  have hpF : T.par x ∈ F := hin _ (Sym2.mem_mk_right _ _)
  have hmem : edgeOf T x ∈ (symmDiff (T.anc x) (T.anc (T.par x))).image (edgeOf T) := by
    refine Finset.mem_image_of_mem _ (Finset.mem_symmDiff.mpr (Or.inl ⟨mem_anc.mpr ⟨hx, isAnc_refl _⟩,
      not_mem_anc_par hx⟩))
  rw [← transport_symmDiff hFpar' hFo' hlink hxF hpF] at hmem
  obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hmem
  refine ⟨y, ?_, hye⟩
  rcases Finset.mem_union.mp (symmDiff_anc_sub (hFo' x hxF) (hFo' _ hpF) hy) with h | h
  · obtain ⟨h1, h2⟩ := up_sub F hFpar' hFo' hxF y h; exact Finset.mem_erase.mpr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := up_sub F hFpar' hFo' hpF y h; exact Finset.mem_erase.mpr ⟨h2, h1⟩

lemma treeDist_lift {t : Fin n → ℝ} {u v : Fin n} (hu : u ∈ F) (hv : v ∈ F) :
    treeDist (edges T) (liftE T' t) u v = distR T' t u v := by
  rw [treeDist_eq, ← sum_transport hFpar' hFo' hlink (liftE T' t) hu hv]
  exact Finset.sum_congr rfl fun y hy => liftE_edgeOf t (mem_symmDiff_ne_root hy)

lemma treeDist_restrict (t' : Sym2 (Fin n) → ℝ) {u v : Fin n} (hu : u ∈ F) (hv : v ∈ F) :
    distR T' (fun y => t' (edgeOf T' y)) u v = treeDist (edges T) t' u v := by
  rw [treeDist_eq, ← sum_transport hFpar' hFo' hlink t' hu hv]; rfl

lemma adm_lift_R (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    {lam r : ℝ} {t : Fin n → ℝ} (ht : AdmissibleR T' d F o lam r t) :
    MTSP813.Admissible d (edges T) F o lam r (liftE T' t) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ht
  refine ⟨fun e he => ?_, fun e he => ?_, fun u hu v hv => ?_, fun v hv x hx => ?_, fun v hv => ?_⟩
  · unfold liftE
    refine Finset.sum_eq_zero fun x hx => h0 x fun hxF => ?_
    obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hxF
    exact he ((Finset.mem_filter.mp hx).2.2 ▸ inside_of_frag hFpar' hFo' hlink hxF hxo)
  · by_cases hex : ∃ y ∈ F.erase o, edgeOf T' y = e
    · obtain ⟨y, hy, rfl⟩ := hex
      obtain ⟨hyo, hyF⟩ := Finset.mem_erase.mp hy
      have hyr := ne_root' hFpar' hFo' hyF hyo
      rw [liftE_edgeOf t hyr]; unfold edgeOf; rw [MTSP813.edgeCost_mk d hsymm]
      exact h1 y hyr
    · push Not at hex
      have : liftE T' t e = 0 := by
        unfold liftE
        refine Finset.sum_eq_zero fun x hx => h0 x fun hxF => hex x hxF (Finset.mem_filter.mp hx).2.2
      rw [this]; exact ⟨le_rfl, edgeCost_nonneg d hd0 e⟩
  · rw [treeDist_lift hFpar' hFo' hlink ho hu hv]; exact h2 u hu v hv
  · rw [treeDist_lift hFpar' hFo' hlink ho hv ho]; exact h3 v hv x hx
  · rw [treeDist_lift hFpar' hFo' hlink ho hv ho]; exact h4 v hv

lemma adm_restrict_R (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    {lam r : ℝ} {t' : Sym2 (Fin n) → ℝ} (ht : MTSP813.Admissible d (edges T) F o lam r t') :
    AdmissibleR T' d F o lam r (fun y => t' (edgeOf T' y)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ht
  have hsupp : ∀ y, y ∉ F.erase o → t' (edgeOf T' y) = 0 := by
    intro y hy
    refine h0 _ fun hin => ?_
    obtain ⟨z, hz, hze⟩ := frag_of_inside hFpar' hFo' hlink ho hin
    have hzy : z = y := edgeOf_injective hze
    exact hy (hzy ▸ hz)
  refine ⟨hsupp, fun y hy => ?_, fun u hu v hv => ?_, fun v hv x hx => ?_, fun v hv => ?_⟩
  · show 0 ≤ t' (edgeOf T' y) ∧ t' (edgeOf T' y) ≤ d y (T'.par y)
    by_cases hyF : y ∈ F.erase o
    · obtain ⟨hyo, hyF⟩ := Finset.mem_erase.mp hyF
      have := h1 _ (hlink y hyF hyo)
      rw [MTSP813.edgeCost_mk d hsymm] at this; exact this
    · rw [hsupp y hyF]; exact ⟨le_rfl, hd0 _ _⟩
  · rw [treeDist_restrict hFpar' hFo' hlink ho t' hu hv]; exact h2 u hu v hv
  · rw [treeDist_restrict hFpar' hFo' hlink ho t' hv ho]; exact h3 v hv x hx
  · rw [treeDist_restrict hFpar' hFo' hlink ho t' hv ho]; exact h4 v hv

omit ho in

lemma sum_liftE_eq (t : Fin n → ℝ) (ht0 : ∀ x, x ∉ F.erase o → t x = 0) (S : Finset (Sym2 (Fin n)))
    (hS : ∀ x ∈ F.erase o, edgeOf T' x ∈ S) :
    ∑ e ∈ S, liftE T' t e = ∑ x, t x := by
  unfold liftE
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ F.erase o
  · obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hx
    have hxr := ne_root' hFpar' hFo' hxF hxo
    rw [Finset.sum_eq_single (edgeOf T' x)]
    · simp [hxr]
    · intro e _ he; rw [if_neg]; rintro ⟨-, h⟩; exact he h.symm
    · intro h; exact absurd (hS x hx) h
  · rw [ht0 x hx]; simp

omit ho in
lemma sum_liftE_ge (t : Fin n → ℝ) (ht0 : ∀ x, x ∉ F.erase o → t x = 0) (htnn : ∀ x, 0 ≤ t x)
    (S : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) (hS : ∀ x ∈ A ∩ F.erase o, edgeOf T' x ∈ S) :
    ∑ x ∈ A, t x ≤ ∑ e ∈ S, liftE T' t e := by
  unfold liftE
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hnn : ∀ x, 0 ≤ ∑ e ∈ S, (if x ≠ T'.root ∧ edgeOf T' x = e then t x else 0) := fun x =>
    Finset.sum_nonneg fun e _ => by split_ifs; exact htnn x; exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hnn x)
  refine Finset.sum_le_sum fun x hxA => ?_
  by_cases hx : x ∈ F.erase o
  · obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hx
    have hxr := ne_root' hFpar' hFo' hxF hxo
    rw [Finset.sum_eq_single (edgeOf T' x)]
    · simp [hxr]
    · intro e _ he; rw [if_neg]; rintro ⟨-, h⟩; exact he h.symm
    · intro h; exact absurd (hS x (Finset.mem_inter.mpr ⟨hxA, hx⟩)) h
  · have h := hnn x; rw [ht0 x hx] at h ⊢; exact h

end Adm

lemma edge_mem_HE {T T' : RTree (Fin n)} {F : Finset (Fin n)} {o : Fin n} {H : Finset (Fin n)}
    (hFpar' : ∀ x ∈ F, x ≠ o → T'.par x ∈ F) (hFo' : ∀ x ∈ F, T'.IsAnc o x)
    (hlink : ∀ x ∈ F, x ≠ o → s(x, T'.par x) ∈ edges T)
    (hdis2 : ∀ x ∈ F, x ≠ o → T'.par x ≠ T.par x → T'.par x ∈ H)
    {x : Fin n} (hx : x ∈ F) (hxo : x ≠ o) (hxH : x ∈ H) : edgeOf T' x ∈ H.image (edgeOf T) := by
  rcases link_cases hFpar' hFo' hlink hx hxo with h | ⟨-, h⟩
  · refine Finset.mem_image.mpr ⟨x, hxH, ?_⟩; unfold edgeOf; rw [h]
  · by_cases hag : T'.par x = T.par x
    · refine Finset.mem_image.mpr ⟨x, hxH, ?_⟩; unfold edgeOf; rw [hag]
    · refine Finset.mem_image.mpr ⟨T'.par x, hdis2 x hx hxo hag, ?_⟩
      unfold edgeOf; rw [h]; exact Sym2.eq_swap

theorem lemma_8_11_R2_of_cover {ι : Type*} [Fintype ι] (T T' : RTree (Fin n)) (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x)
    (hlink : ∀ j, ∀ x ∈ F j, x ≠ o j → s(x, T'.par x) ∈ edges T)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hdis : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ≠ T.par x → x ∈ H ∧ T'.par x ∈ H)
    (hH2 : ∀ j b c, s(b, c) ∈ edges T → b ∈ F j → c ∉ F j → ∀ y ∈ T'.up (o j) b, y ∈ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T'.par x = o i → x ∈ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, (∀ y ∈ T'.up (o j) a, y ∈ H) ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, AdmissibleR T' d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', AdmissibleR T' d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T'.root, t' x ≤ ∑ x ∈ Finset.univ.erase T'.root, t j x)
    (τ : ℝ) (hτ : ∀ y, IsFracCover T' d σ F o (fun j => discretize σ (t j)) y →
      τ ≤ σ * ∑ s ∈ allSegs (fun j => discretize σ (t j)), y s) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (discretize σ (t j) x : ℝ) - 2 * τ := by
  set N : ι → Fin n → ℕ := fun j => discretize σ (t j) with hNdef
  set nr := Finset.univ.erase T.root with hnr
  set E := edges T with hE
  set HE := H.image (edgeOf T) with hHE
  set U : Sym2 (Fin n) → ℝ := liftE T (fun x => σ * m x) with hUdef
  have hinj := edgeOf_injective (T := T)
  have hloop : ∀ a, s(a, a) ∉ E := by
    intro a ha
    obtain ⟨x, hx, hxe⟩ := mem_edges.mp ha
    rcases Sym2.eq_iff.mp hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact par_ne_self hx (h2.trans h1.symm)
    · exact par_ne_self hx (h2.trans h1.symm)
  have hroot' : ∀ j, T'.root ∉ (F j).erase (o j) := fun j h => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h
    exact ne_root'' (hFo' j) h2 h1 rfl
  have ht0 : ∀ j x, 0 ≤ t j x := by
    intro j x
    by_cases hx : x = T'.root
    · subst hx; rw [(ht j).1 _ (hroot' j)]
    · exact ((ht j).2.1 x hx).1
  have hNle : ∀ j x, σ * (N j x : ℝ) ≤ t j x := fun j x => disc_le hσ (ht0 j x)
  have hmemH : ∀ x, edgeOf T x ∈ HE ↔ x ∈ H := fun x => by
    rw [hHE, Finset.mem_image]
    exact ⟨fun ⟨y, hy, he⟩ => hinj he ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  have hHE' : ∀ j, ∀ y ∈ F j, y ≠ o j → y ∈ H → edgeOf T' y ∈ HE := fun j y hy hyo hyH =>
    edge_mem_HE (hFpar' j) (hFo' j) (hlink j) (fun x hx hxo h => (hdis j x hx hxo h).2) hy hyo hyH
  have hpath : ∀ j, ∀ b ∈ F j, (∀ y ∈ T'.up (o j) b, y ∈ H) → pathEdges E b (o j) ⊆ HE := by
    intro j b hb hbH e he
    rw [hE, pathEdges_eq, ← transport_symmDiff (hFpar' j) (hFo' j) (hlink j) hb (ho j),
      symmDiff_up' (hFpar' j) (hFo' j) (hlink j) hb] at he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hyF, hyo⟩ := up_sub (F j) (hFpar' j) (hFo' j) hb y hy
    exact hHE' j y hyF hyo (hbH y hy)

  have h813 := MTSPS8C.claim_8_13_shared d hsymm E (isTree_edges T) hloop U
    (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_edges.mp he
      rw [hUdef, liftE_edgeOf _ hx, edgeCost_edgeOf d hsymm]
      exact ⟨mul_nonneg hσ.le (Nat.cast_nonneg _), hUw x hx⟩)
    (by intro u v; rw [hUdef, treeDist_liftE, dist_cast]; exact hUd u v)
    F o hF HE lam r hlam
    (by
      intro e he heH
      obtain ⟨x, hx, rfl⟩ := mem_edges.mp he
      have hxH : x ∉ H := fun h => heH ((hmemH x).mpr h)
      obtain ⟨j, hxj, hxo⟩ := hH1 x hx hxH
      have hag : T'.par x = T.par x := by by_contra h; exact hxH (hdis j x hxj hxo h).1
      refine ⟨j, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hxj
      · rw [← hag]; exact hFpar' j _ hxj hxo)
    (fun j b c hbc hb hc => hpath j b hb (hH2 j b c hbc hb hc))
    (by
      intro j v hv
      obtain ⟨a, ha, haH, hva⟩ := hH3 j v hv
      refine ⟨a, ha, hpath j a ha haH, ?_⟩
      rw [hUdef, treeDist_liftE, dist_cast]; exact hva)
    (fun j => liftE T' (t j))
    (fun j => adm_lift_R (hFpar' j) (hFo' j) (hlink j) (ho j) d hsymm hd0 (ht j))
    (by
      intro j t' ht'
      have h1 := hopt j _ (adm_restrict_R (hFpar' j) (hFo' j) (hlink j) (ho j) d hsymm hd0 ht')
      have hsupp := (adm_restrict_R (hFpar' j) (hFo' j) (hlink j) (ho j) d hsymm hd0 ht').1
      have e1 : ∑ e ∈ E, liftE T' (t j) e = ∑ x ∈ Finset.univ.erase T'.root, t j x := by
        rw [sum_liftE_eq (hFpar' j) (hFo' j) (hlink j) (t j) (ht j).1 E (fun x hx => hlink j x
          (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))]
        exact (Finset.sum_erase _ ((ht j).1 _ (hroot' j))).symm
      rw [e1]
      refine le_trans (le_of_eq ?_) h1

      have hin : ∀ e ∈ E, t' e ≠ 0 → ∃ y ∈ (F j).erase (o j), edgeOf T' y = e := by
        intro e he hne
        by_contra hno
        exact hne (ht'.1 e fun hin => hno (frag_of_inside (hFpar' j) (hFo' j) (hlink j) (ho j) hin))
      calc ∑ e ∈ E, t' e = ∑ e ∈ ((F j).erase (o j)).image (edgeOf T'), t' e := by
            refine (Finset.sum_subset (fun e he => ?_) (fun e he hn => ?_)).symm
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
              exact hlink j y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
            · by_contra hne
              obtain ⟨y, hy, rfl⟩ := hin e he hne
              exact hn (Finset.mem_image_of_mem _ hy)
        _ = ∑ y ∈ (F j).erase (o j), t' (edgeOf T' y) := Finset.sum_image fun a _ b _ h => edgeOf_injective h
        _ = ∑ y ∈ Finset.univ.erase T'.root, t' (edgeOf T' y) := by
            refine Finset.sum_subset (fun y hy => Finset.mem_erase.mpr ⟨fun h => hroot' j (h ▸ hy),
              Finset.mem_univ _⟩) fun y _ hy => hsupp y hy)

  have eW : ∑ e ∈ E \ HE, DoublingMST.edgeCost d e = ∑ x ∈ nr \ H, d x (T.par x) := by
    rw [hE, edges, hHE, ← Finset.image_sdiff _ _ hinj, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun x _ => edgeCost_edgeOf d hsymm x
  have eD : ∑ e ∈ E, (DoublingMST.edgeCost d e - U e) = ∑ x ∈ nr, (d x (T.par x) - σ * m x) := by
    rw [hE, sum_edges]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [edgeCost_edgeOf d hsymm, hUdef, liftE_edgeOf _ (Finset.ne_of_mem_erase hx)]
  have eT : ∀ j, ∑ e ∈ E, liftE T' (t j) e = ∑ x, t j x := fun j =>
    sum_liftE_eq (hFpar' j) (hFo' j) (hlink j) (t j) (ht j).1 E (fun x hx => hlink j x
      (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  have eA : ∀ j, ∑ x ∈ H, t j x ≤ ∑ e ∈ E ∩ HE, liftE T' (t j) e := fun j =>
    sum_liftE_ge (hFpar' j) (hFo' j) (hlink j) (t j) (ht j).1 (ht0 j) _ H (fun x hx => by
      obtain ⟨hxH, hx⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_inter.mpr ⟨hlink j x hxF hxo, hHE' j x hxF hxo hxH⟩)
  simp only [eT] at h813
  rw [eW, eD] at h813

  obtain ⟨y, hy01, hycov, hycost⟩ := claim_8_14_R2 T T' d hsymm σ hσ m hUw hUd F o hF ho hFpar' hFo'
    hlink H hHup hH1 (fun j x hx hxo h => (hdis j x hx hxo h).1) hH2 hHroot N
    (by
      intro j x hx
      have : t j x = 0 := (ht j).1 x (fun h => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h; exact h1 (hx h2))
      simp [hNdef, discretize, this])
    (fun j x hx hxo => (hNle j x).trans ((ht j).2.1 x (ne_root'' (hFo' j) hx hxo)).2)
    (by
      intro j v hv x hx
      have h1 := (ht j).2.2.2.1 v hv x hx
      rw [distR_up _ (hFo' j v hv)] at h1
      refine le_trans ?_ h1
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hNle j y)
  have hτy := hτ y ⟨hy01, hycov⟩

  have hround : ∀ j, ∑ x, t j x - ∑ x, σ * (N j x : ℝ) ≤ ∑ _x ∈ (F j).erase (o j), σ := by
    intro j
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ((F j).erase (o j)))]
    · refine Finset.sum_le_sum fun x _ => ?_
      have := lt_disc hσ (t j x)
      simp only [hNdef, discretize]
      linarith
    · intro x _ hx
      have : t j x = 0 := (ht j).1 x hx
      simp [hNdef, discretize, this]
  have hcount : ∑ j, ∑ _x ∈ (F j).erase (o j), σ ≤ ((n - 1 : ℕ) : ℝ) * σ := by
    have h := sum_disj_le (fun _ => σ) (Finset.univ.erase T'.root)
      (fun i j hij => hF hij)
      (fun j x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨ne_root'' (hFo' j) h2 h1, Finset.mem_univ _⟩)
      (fun _ _ => hσ.le)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hAH : ∀ j, ∑ x ∈ H, σ * (N j x : ℝ) ≤ ∑ e ∈ E ∩ HE, liftE T' (t j) e := fun j =>
    (Finset.sum_le_sum fun x _ => hNle j x).trans (eA j)

  set AHd := ∑ j, ∑ x ∈ H, σ * (N j x : ℝ)
  set AHr := ∑ j, ∑ e ∈ E ∩ HE, liftE T' (t j) e
  set D := ∑ x ∈ nr, (d x (T.par x) - σ * m x)
  have hlam0 : 0 < lam := by linarith
  have hκ0 : 0 ≤ 1 - 1 / lam := by
    rw [sub_nonneg, div_le_one hlam0]; exact hlam
  have hA : AHd ≤ AHr := Finset.sum_le_sum fun j _ => hAH j
  have hκA : (1 - 1 / lam) * AHd ≤ (1 - 1 / lam) * AHr := mul_le_mul_of_nonneg_left hA hκ0
  have hκe : (1 - 1 / lam) * AHd = AHd - AHd / lam := by ring
  have hR : ∑ j, ∑ x, t j x - ∑ j, ∑ x, σ * (N j x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * σ := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun j _ => hround j).trans hcount
  have hy' : σ * ∑ s ∈ allSegs N, y s ≤ AHd / 2 + 3 * D := by
    refine hycost.trans (le_of_eq ?_)
    congr 2
  linarith

theorem lemma_8_11_R2 {ι : Type*} [Fintype ι] (T T' : RTree (Fin n)) (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar' : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ∈ F j)
    (hFo' : ∀ j, ∀ x ∈ F j, T'.IsAnc (o j) x)
    (hlink : ∀ j, ∀ x ∈ F j, x ≠ o j → s(x, T'.par x) ∈ edges T)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hdis : ∀ j, ∀ x ∈ F j, x ≠ o j → T'.par x ≠ T.par x → x ∈ H ∧ T'.par x ∈ H)
    (hH2 : ∀ j b c, s(b, c) ∈ edges T → b ∈ F j → c ∉ F j → ∀ y ∈ T'.up (o j) b, y ∈ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T'.par x = o i → x ∈ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, (∀ y ∈ T'.up (o j) a, y ∈ H) ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, AdmissibleR T' d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', AdmissibleR T' d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T'.root, t' x ≤ ∑ x ∈ Finset.univ.erase T'.root, t j x) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (discretize σ (t j) x : ℝ) - 2 * tau T' d σ F o (fun j => discretize σ (t j)) :=
  lemma_8_11_R2_of_cover T T' d hsymm hd0 σ hσ m hUw hUd F o hF ho hFpar' hFo' hlink H hHup hH1 hdis hH2
    hHroot lam r hlam hH3 t ht hopt _ (fun _ hy => tau_le hσ.le hy)

end MTSPR2

end ASM51


section ASM52
-- from Solutions.S8.Skeleton

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n : ℕ} {I : Inst n} {Co : Core I}

def Core.SNVertex (Co : Core I) (u : Fin n) : Prop := u = I.T.root ∨ u ∈ Co.hullV

lemma wBP_nonneg (Cm : Cmp I Co) (Δ : CellDec Co) (P : Δ.Idx) : 0 ≤ Δ.wBP Cm P := by
  refine Finset.sum_nonneg fun g hg => ?_
  have := Cm.hCsle g (mem_edgeFinset.mp (Finset.mem_filter.mp hg).1)
  linarith

lemma ws_bounds (Cm : Cmp I Co) (x : Fin n) (hx : x ≠ I.T.root) :
    0 ≤ Cm.ws x ∧ Cm.ws x ≤ I.d x (I.T.par x) := by
  have he : MTSP811E.edgeOf I.T x ∈ I.E := I.hTE ▸ MTSP811E.edgeOf_mem hx
  have h := Cm.hS.1 _ he
  rw [MTSP811E.edgeCost_edgeOf I.d I.symm] at h
  exact h

lemma sum_ws (Cm : Cmp I Co) : ∑ x ∈ I.nr, Cm.ws x = Cm.wTot := by
  unfold Cmp.wTot Cmp.ws Inst.vw Inst.nr
  rw [← I.hTE, MTSP811E.sum_edges]

lemma sum_wT_le (I : Inst n) : ∑ x ∈ I.nr, I.d x (I.T.par x) ≤ I.M := by
  have h := I.treeWeight_le_M
  rw [← I.hTE, MTSP811E.sum_edges] at h
  unfold Inst.nr
  simpa only [MTSP811E.edgeCost_edgeOf I.d I.symm] using h

lemma sum_inside (Δ : CellDec Co) (f : Sym2 (Fin Co.m) → ℝ) :
    ∑ P, ∑ g ∈ Co.C.G.edgeFinset.filter (MTSPGLE.Inside Δ.nodes P), f g = ∑ g ∈ Co.C.G.edgeFinset, f g := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  induction g using Sym2.ind with
  | h a b =>
    have hadj : Co.C.G.Adj a b := mem_edgeFinset.mp hg
    obtain ⟨P, hP, huniq⟩ := Δ.hedge' a b hadj
    rw [Finset.sum_eq_single P]
    · rw [if_pos]
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hP.1
      · exact hP.2
    · intro R _ hRP
      rw [if_neg]
      intro hin
      exact hRP (huniq R ⟨hin a (Sym2.mem_mk_left a b), hin b (Sym2.mem_mk_right a b)⟩)
    · intro h; exact absurd (Finset.mem_univ P) h

section Contracted
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par)

variable (Δ : CellDec Co)

theorem U_dominated (hσ : 0 < pr.σ) :
    (∀ x, x ≠ I.T.root → pr.σ * Cm.Udisc pr.σ x ≤ I.d x (I.T.par x)) ∧
    (∀ u v, pr.σ * (I.T.dist (Cm.Udisc pr.σ) u v : ℝ) ≤ I.d u v) := by
  have hfl : ∀ x, x ≠ I.T.root → pr.σ * Cm.Udisc pr.σ x ≤ Cm.ws x := by
    intro x hx
    have h0 := (ws_bounds Cm x hx).1
    have := Nat.floor_le (div_nonneg h0 hσ.le)
    unfold Cmp.Udisc
    calc pr.σ * (⌊Cm.ws x / pr.σ⌋₊ : ℝ) ≤ pr.σ * (Cm.ws x / pr.σ) := mul_le_mul_of_nonneg_left this hσ.le
      _ = Cm.ws x := by field_simp
  refine ⟨fun x hx => (hfl x hx).trans (ws_bounds Cm x hx).2, fun u v => ?_⟩
  have hd := Cm.hS.2 u v
  rw [← I.hTE, MTSP811E.treeDist_eq] at hd
  refine le_trans ?_ hd
  unfold MTSP814E.RTree.dist
  rw [Nat.cast_sum, Finset.mul_sum]
  have hle : ∀ x ∈ symmDiff (I.T.anc u) (I.T.anc v),
      pr.σ * (Cm.Udisc pr.σ x : ℝ) ≤ Cm.wS (MTSP811E.edgeOf I.T x) := fun x hx =>
    hfl x (MTSP811E.mem_symmDiff_ne_root (by convert hx))
  convert Finset.sum_le_sum hle using 2
  congr <;> exact Subsingleton.elim _ _

theorem D_U_le (hσ : 0 < pr.σ) :
    ∑ x ∈ I.nr, (I.d x (I.T.par x) - pr.σ * Cm.Udisc pr.σ x) ≤ I.M - Cm.wTot + n * pr.σ := by
  have hfl : ∀ x ∈ I.nr, Cm.ws x - pr.σ * Cm.Udisc pr.σ x ≤ pr.σ := by
    intro x _
    have := Nat.lt_floor_add_one (Cm.ws x / pr.σ)
    unfold Cmp.Udisc
    have h2 : Cm.ws x / pr.σ * pr.σ = Cm.ws x := by field_simp
    nlinarith
  have hsum : ∑ x ∈ I.nr, (Cm.ws x - pr.σ * Cm.Udisc pr.σ x) ≤ n * pr.σ := by
    refine (Finset.sum_le_sum hfl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hσ.le
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  have e : ∑ x ∈ I.nr, (I.d x (I.T.par x) - pr.σ * Cm.Udisc pr.σ x) =
      ∑ x ∈ I.nr, I.d x (I.T.par x) - ∑ x ∈ I.nr, Cm.ws x +
        ∑ x ∈ I.nr, (Cm.ws x - pr.σ * Cm.Udisc pr.σ x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [e, sum_ws]
  have := sum_wT_le I
  linarith

theorem ws_le_wT (x : Fin n) (hx : x ≠ I.T.root) : Cm.ws x ≤ I.d x (I.T.par x) :=
  (ws_bounds Cm x hx).2

end Contracted

theorem sum_cells (Cm : Cmp I Co) (Δ : CellDec Co) :
    ∑ P, Δ.wP P = ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f ∧ ∑ P, Δ.wBP Cm P = Cm.wB := by
  refine ⟨sum_inside Δ Co.C.w, ?_⟩
  unfold CellDec.wBP Cmp.wB
  rw [sum_inside Δ (fun g => Co.C.w g - Cm.Cs.w g), Finset.sum_sub_distrib]

end MTSPS8E

end ASM52


section ASM53
-- from Solutions.S8.A_Basic

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

lemma wt_dist_triangle {X : Type*} [Fintype X] (T : WeightedTree X) (a b c : X) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  rw [MTSPAL.WT.dist_eq_sum, MTSPAL.WT.dist_eq_sum, MTSPAL.WT.dist_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hw := T.w_nonneg e (mem_edgeFinset.mp he)
  have key : e ∈ (T.path a c).edges → e ∈ (T.path a b).edges ∨ e ∈ (T.path b c).edges := by
    intro h
    rw [MTSPAL.WT.mem_path_edges] at h ⊢
    rw [MTSPAL.WT.mem_path_edges]
    by_contra h'
    push Not at h'
    exact h (h'.1.trans h'.2)
  split_ifs with h1 h2 h3 h3 <;> first | linarith | (exfalso; rcases key h1 with h | h <;> contradiction)

lemma anc_root_eq : I.T.anc I.T.root = ∅ := by
  ext x
  simp only [mem_anc, Finset.notMem_empty, iff_false, not_and]
  intro hx h
  exact hx (eq_root_of_isAnc_root h)

lemma mem_hull_of_anc {X : Finset (Fin n)} (hrX : I.T.root ∈ X) {a y : Fin n} (ha : a ∈ X)
    (hy : y ∈ I.T.anc a) : MTSP811E.edgeOf I.T y ∈ hull I.E X := by
  have hyr : y ≠ I.T.root := (mem_anc.mp hy).1
  have hE : MTSP811E.edgeOf I.T y ∈ I.E := I.hTE ▸ MTSP811E.edgeOf_mem hyr
  refine Finset.mem_filter.mpr ⟨hE, a, ha, I.T.root, hrX, ?_⟩
  rw [← I.hTE, MTSP811E.pathEdges_eq, anc_root_eq, ← Finset.bot_eq_empty, symmDiff_bot]
  exact Finset.mem_image_of_mem _ hy

lemma exists_of_mem_hull {X : Finset (Fin n)} {x : Fin n}
    (hx : MTSP811E.edgeOf I.T x ∈ hull I.E X) : ∃ a ∈ X, I.T.IsAnc x a := by
  obtain ⟨-, u, hu, v, hv, he⟩ := Finset.mem_filter.mp hx
  rw [← I.hTE, MTSP811E.pathEdges_eq] at he
  obtain ⟨x', hx', hxe⟩ := Finset.mem_image.mp he
  have := MTSP811E.edgeOf_injective hxe
  subst this
  rcases Finset.mem_symmDiff.mp hx' with h | h
  · exact ⟨u, hu, (mem_anc.mp h.1).2⟩
  · exact ⟨v, hv, (mem_anc.mp h.1).2⟩

lemma treeDist_wS (Cm : Cmp I Co) (u v : Fin n) :
    treeDist I.E Cm.wS u v = ∑ x ∈ symmDiff (I.T.anc u) (I.T.anc v), Cm.ws x := by
  rw [← I.hTE, MTSP811E.treeDist_eq]; rfl

lemma treeDist_wS_comm (Cm : Cmp I Co) (u v : Fin n) :
    treeDist I.E Cm.wS u v = treeDist I.E Cm.wS v u := by
  rw [treeDist_wS, treeDist_wS, symmDiff_comm]

lemma wS_nonneg_E (Cm : Cmp I Co) : ∀ e ∈ I.E, 0 ≤ Cm.wS e := fun e he => (Cm.hS.1 e he).1

lemma wS_zero_of_mem (Cm : Cmp I Co) {e : Sym2 (Fin n)} (he : e ∈ I.E)
    (h1 : e ∈ hull I.E (Co.S ∪ Co.N)) (h2 : e ∉ hull I.E Co.S) : Cm.wS e = 0 := by
  have h := Cm.hS1 e he
  have hw1 : Cm.w1 e = 0 := by
    rw [Cm.h1def]; simp only [Finset.mem_sdiff, h1, h2, not_false_eq_true, and_self, if_true]
  linarith [h.1, h.2]

lemma hull_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) : hull I.E X ⊆ hull I.E Y := by
  intro e he
  obtain ⟨hE, u, hu, v, hv, hp⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hE, u, h hu, v, h hv, hp⟩

lemma root_mem_SN : I.T.root ∈ Co.S ∪ Co.N := Finset.mem_union_left _ Co.hroot

theorem height_le_pf (Cm : Cmp I Co) (v : Fin n) :
    ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y ≤ Co.r := by
  obtain ⟨u, hu, hdu⟩ := Co.hnet v
  have hdom := Cm.hS.2 v u
  rw [treeDist_wS] at hdom
  refine le_trans ?_ (hdom.trans hdu)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro y hy
    have hyH : y ∉ Co.hullV := not_mem_of_mem_up_att (T := I.T) hy
    rw [mem_up] at hy
    refine Finset.mem_symmDiff.mpr (Or.inl ⟨mem_anc.mpr ⟨hy.1, hy.2.1⟩, fun hyu => hyH ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩,
      mem_hull_of_anc root_mem_SN hu hyu⟩
  · intro y hy _
    exact (ws_bounds Cm y (MTSP811E.mem_symmDiff_ne_root hy)).1

lemma sum_hullV (Cm : Cmp I Co) :
    ∑ x ∈ Co.hullV, Cm.ws x = ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f := by
  rw [← Cm.hSw]
  have himg : Co.hullV.image (MTSP811E.edgeOf I.T) = hull I.E (Co.S ∪ Co.N) := by
    ext e
    simp only [Finset.mem_image, Core.hullV, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
    · intro he
      have heE : e ∈ MTSP811E.edges I.T := I.hTE ▸ Finset.filter_subset _ _ he
      obtain ⟨x, hx, rfl⟩ := MTSP811E.mem_edges.mp heE
      exact ⟨x, ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, he⟩, rfl⟩
  have h1 : ∑ x ∈ Co.hullV, Cm.ws x = ∑ e ∈ hull I.E (Co.S ∪ Co.N), Cm.wS e := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => MTSP811E.edgeOf_injective h)]; rfl
  rw [h1, ← Finset.sum_sdiff (hull_mono (I := I) Finset.subset_union_left)]
  rw [Finset.sum_eq_zero (s := hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S), zero_add]
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
  exact wS_zero_of_mem Cm (Finset.filter_subset _ _ h1) h1 h2

theorem hanging_sum_pf (Cm : Cmp I Co) :
    ∑ x ∈ I.nr.filter Co.Hanging, Cm.ws x = Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f := by
  rw [← sum_ws Cm, ← sum_hullV Cm, ← Finset.sum_filter_add_sum_filter_not I.nr Co.Hanging]
  have : I.nr.filter (fun x => ¬ Co.Hanging x) = Co.hullV := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      by_contra h'
      exact h ⟨Finset.ne_of_mem_erase hx, h'⟩
    · intro hx
      exact ⟨Finset.filter_subset _ _ hx, fun h => h.2 hx⟩
  rw [this]; ring

noncomputable def hullSV (Co : Core I) : Finset (Fin n) :=
  I.nr.filter (fun x => MTSP811E.edgeOf I.T x ∈ hull I.E Co.S)

noncomputable def projS (Co : Core I) (x : Fin n) : Fin n := I.T.att (hullSV Co) x

lemma projS_core (x : Fin n) : Co.CoreVertex (projS Co x) := by
  rcases att_mem (T := I.T) (hullSV Co) x with h | h
  · exact Or.inr ⟨_, (Finset.mem_filter.mp h).2, Sym2.mem_mk_left _ _⟩
  · rw [projS, h]; exact Or.inl Co.hroot

lemma treeDist_projS (Cm : Cmp I Co) {x a : Fin n} (ha : a ∈ Co.S ∪ Co.N) (hxa : I.T.IsAnc x a) :
    treeDist I.E Cm.wS x (projS Co x) = 0 := by
  rw [treeDist_wS]
  show ∑ y ∈ symmDiff (I.T.anc x) (I.T.anc (I.T.att (hullSV Co) x)), Cm.ws y = 0
  rw [MTSP811E.symmDiff_anc_eq_up (att_isAnc _ _)]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hyS : y ∉ hullSV Co := not_mem_of_mem_up_att (T := I.T) hy
  rw [mem_up] at hy
  have hya : y ∈ I.T.anc a := mem_anc.mpr ⟨hy.1, isAnc_trans hy.2.1 hxa⟩
  have h1 := mem_hull_of_anc root_mem_SN ha hya
  have h2 : MTSP811E.edgeOf I.T y ∉ hull I.E Co.S := fun h =>
    hyS (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩, h⟩)
  exact wS_zero_of_mem Cm (Finset.filter_subset _ _ h1) h1 h2

lemma SN_anc (x : Fin n) (hx : Co.SNVertex x) : ∃ a ∈ Co.S ∪ Co.N, I.T.IsAnc x a := by
  rcases hx with rfl | hx
  · exact ⟨_, root_mem_SN, isAnc_refl _⟩
  · exact exists_of_mem_hull (Finset.mem_filter.mp hx).2

theorem align_SN_pf (Cm : Cmp I Co) (x y : Fin n) (hx : Co.SNVertex x) (hy : Co.SNVertex y) :
    Cm.Cs.dist (Co.q x) (Co.q y) = treeDist I.E Cm.wS x y := by
  obtain ⟨a, ha, hxa⟩ := SN_anc x hx
  obtain ⟨b, hb, hyb⟩ := SN_anc y hy
  set cx := projS Co x
  set cy := projS Co y
  have hx0 := treeDist_projS Cm ha hxa
  have hy0 := treeDist_projS Cm hb hyb
  have hx0' : treeDist I.E Cm.wS cx x = 0 := by rw [treeDist_wS_comm]; exact hx0
  have hnn := wS_nonneg_E Cm
  have t1 := MTSP813.treeDist_triangle I.E Cm.wS hnn x cx y
  have t2 := MTSP813.treeDist_triangle I.E Cm.wS hnn cx cy y
  have hyy : treeDist I.E Cm.wS cy y = 0 := by rw [treeDist_wS_comm]; exact hy0
  have heq := Cm.heqC cx cy (projS_core x) (projS_core y)
  have d1 := wt_dist_triangle Cm.Cs (Co.q cx) (Co.q x) (Co.q cy)
  have d2 := wt_dist_triangle Cm.Cs (Co.q x) (Co.q y) (Co.q cy)
  have e1 := Cm.hdomC cx x
  have e2 := Cm.hdomC y cy
  have hle := Cm.hdomC x y
  refine le_antisymm hle ?_
  linarith

lemma sum_biUnion_le' {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ y ∈ s.biUnion t, 0 ≤ f y) : ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert] at hf ⊢
    rw [Finset.sum_insert ha]
    have hf' : ∀ y ∈ s.biUnion t, 0 ≤ f y := fun y hy => hf y (Finset.mem_union_right _ hy)
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ y ∈ t a ∩ s.biUnion t, f y :=
      Finset.sum_nonneg fun y hy => hf' y (Finset.mem_inter.mp hy).2
    linarith [ih hf']

lemma walk_port (Δ : CellDec Co) {a b : Fin Co.m} (w : Co.C.G.Walk a b) :
    ∀ A ∈ Δ.cells, ∀ B ∈ Δ.cells, A ≠ B → a ∈ A → b ∈ B → ∃ p ∈ Δ.ports, p ∈ w.support := by
  induction w with
  | nil =>
    intro A hA B hB hAB ha hb
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, B, hB, hAB, ha, hb⟩,
      Walk.start_mem_support _⟩
  | @cons a c b hadj w ih =>
    intro A hA B hB hAB ha hb
    obtain ⟨P, ⟨hP, haP, hcP⟩, -⟩ := Δ.hedge a c hadj
    by_cases hPA : P = A
    · subst hPA
      obtain ⟨p, hp, hpw⟩ := ih P hP B hB hAB hcP hb
      exact ⟨p, hp, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hpw⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, P, hP, Ne.symm hPA, ha, haP⟩,
        Walk.start_mem_support _⟩

theorem crossing_has_port_pf (Δ : CellDec Co) (u v : Fin n) (h : Δ.cellOf u ≠ Δ.cellOf v) :
    ∃ p ∈ Δ.ports, p ∈ (Co.C.path (Co.q u) (Co.q v)).support :=
  walk_port Δ _ _ (Δ.hcellOf u).1 _ (Δ.hcellOf v).1 h (Δ.hcellOf u).2 (Δ.hcellOf v).2

lemma sum_RP (Cm : Cmp I Co) (Δ : CellDec Co) :
    ∑ P, Δ.RP Cm P = ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc), Cm.ws x := by
  unfold CellDec.RP
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Co.Hanging x ∧ x ∉ Δ.Zc
  · rw [if_pos hx, Finset.sum_eq_single (Δ.cell x)]
    · rw [if_pos ⟨hx.1, hx.2, rfl⟩]
    · intro P _ hP; rw [if_neg]; rintro ⟨-, -, h⟩; exact hP h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [if_neg]; rintro ⟨h1, h2, -⟩; exact hx ⟨h1, h2⟩

theorem claim_8_2_det_pf (Cm : Cmp I Co) (Δ : CellDec Co) :
    Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f - Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) ≤
      ∑ P, Δ.RP Cm P := by
  rw [sum_RP, ← hanging_sum_pf Cm]
  have hnn : ∀ x ∈ I.nr, 0 ≤ Cm.ws x := fun x hx => (ws_bounds Cm x (Finset.ne_of_mem_erase hx)).1
  have hsplit := Finset.sum_filter_add_sum_filter_not (I.nr.filter Co.Hanging) (fun x => x ∈ Δ.Zc) Cm.ws
  rw [Finset.filter_filter] at hsplit
  have e2 : (I.nr.filter Co.Hanging).filter (fun x => ¬ x ∈ Δ.Zc) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc) := Finset.filter_filter _ _ _
  rw [e2] at hsplit

  have hZ : ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∈ Δ.Zc), Cm.ws x ≤
      Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) := by
    have hsub : I.nr.filter (fun x => Co.Hanging x ∧ x ∈ Δ.Zc) ⊆
        (I.nr.filter Δ.Crossing).biUnion (fun x => I.T.up (Co.att x) x) := by
      intro y hy
      obtain ⟨-, -, hyZ⟩ := Finset.mem_filter.mp hy
      obtain ⟨-, x, hx, hyx⟩ := Finset.mem_filter.mp hyZ
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hx.1.1, Finset.mem_univ _⟩, hx⟩, hyx⟩
    calc _ ≤ ∑ x ∈ (I.nr.filter Δ.Crossing).biUnion (fun x => I.T.up (Co.att x) x), Cm.ws x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => ?_
          obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
          exact (ws_bounds Cm y (mem_up.mp hyx).1).1
      _ ≤ ∑ x ∈ I.nr.filter Δ.Crossing, ∑ y ∈ I.T.up (Co.att x) x, Cm.ws y :=
          sum_biUnion_le' _ _ _ fun y hy => by
            obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
            exact (ws_bounds Cm y (mem_up.mp hyx).1).1
      _ ≤ ∑ x ∈ I.nr.filter Δ.Crossing, Co.r := Finset.sum_le_sum fun x _ => height_le_pf Cm x
      _ = Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

theorem claim_8_2_prob_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) :
    avg (fun ω => ((I.nr.filter (dec ω).Crossing).card : ℝ)) ≤ 3 * I.M / ℓ + n * δ := by
  set cnt : Ω → Fin n → ℝ := fun ω x =>
    ((((dec ω).ports.filter (fun p => p ∈ (Co.C.path (Co.q x) (Co.q (I.T.par x))).support)).card : ℕ) : ℝ)
  have h1 : ∀ ω, ((I.nr.filter (dec ω).Crossing).card : ℝ) ≤ ∑ x ∈ I.nr, cnt ω x := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc
    · obtain ⟨p, hp, hps⟩ := crossing_has_port_pf (dec ω) x (I.T.par x) hc.2
      have : 0 < ((dec ω).ports.filter
          (fun p => p ∈ (Co.C.path (Co.q x) (Co.q (I.T.par x))).support)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hps⟩⟩
      simp only [Nat.cast_one, cnt]
      exact_mod_cast this
    · simp only [Nat.cast_zero, cnt]; positivity
  have h2 := avg_mono h1
  rw [avg_sum] at h2
  have h3 : ∀ x ∈ I.nr, avg (cnt · x) ≤ 3 * I.d x (I.T.par x) / ℓ + δ := by
    intro x _
    refine (hPD.pd_path (Co.q x) (Co.q (I.T.par x))).trans ?_
    have := Co.hq x (I.T.par x)
    gcongr
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at h4
  have hM := sum_wT_le I
  have hcard : ((I.nr.card : ℕ) : ℝ) ≤ n := by
    have := Finset.card_le_univ I.nr
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h5 : (3 * ∑ x ∈ I.nr, I.d x (I.T.par x)) / ℓ ≤ 3 * I.M / ℓ :=
    div_le_div_of_nonneg_right (by linarith) hℓ.le
  have h6 : (I.nr.card : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hcard hδ
  linarith

lemma hullV_up {x : Fin n} (hx : x ∈ Co.hullV) (hp : I.T.par x ≠ I.T.root) : I.T.par x ∈ Co.hullV := by
  obtain ⟨a, ha, hxa⟩ := exists_of_mem_hull (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩,
    mem_hull_of_anc root_mem_SN ha (mem_anc.mpr ⟨hp, isAnc_trans (isAnc_par x) hxa⟩)⟩

lemma up_att_par {v y : Fin n} (hy : y ∈ I.T.up (Co.att v) v) (hp : I.T.par y ≠ I.T.root) :
    I.T.par y ∈ Co.hullV ∨ I.T.par y ∈ I.T.up (Co.att v) v := by
  obtain ⟨h1, h2, -, h4⟩ := isAnc_of_mem_up (att_isAnc (T := I.T) Co.hullV v) hy
  have h5 : I.T.IsAnc (Co.att v) (I.T.par y) := isAnc_par_of_ne h1 h2.symm
  by_cases he : I.T.par y = Co.att v
  · left
    rcases att_mem (T := I.T) Co.hullV v with h | h
    · rw [he]; exact h
    · exact absurd (he.trans h) hp
  · right
    rw [mem_up]
    exact ⟨hp, isAnc_trans (isAnc_par y) h4, fun h => he (isAnc_antisymm h h5)⟩

lemma self_mem_up_att {v : Fin n} (hv : v ≠ I.T.root) (hvH : v ∉ Co.hullV) :
    v ∈ I.T.up (Co.att v) v := by
  rw [mem_up]
  refine ⟨hv, isAnc_refl v, fun h => ?_⟩
  have he := isAnc_antisymm h (att_isAnc (T := I.T) Co.hullV v)
  rcases att_mem (T := I.T) Co.hullV v with h' | h'
  · exact hvH (he ▸ h')
  · exact hv (he.trans h')

theorem H_up_pf (pr : Par) (Δ : CellDec Co) :
    ∀ x ∈ Δ.H pr, I.T.par x ≠ I.T.root → I.T.par x ∈ Δ.H pr := by
  intro x hx hp
  have hpn : I.T.par x ∈ I.nr := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
  simp only [CellDec.H, Finset.mem_union] at hx ⊢
  rcases hx with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (hullV_up h hp)))
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    rcases up_att_par hxv hp with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpn, v, hv, h'⟩)))
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    have hup : ∀ w, Δ.GuardedCon pr w → x ∈ I.T.up (Co.att w) w →
        I.T.par x ∈ Co.hullV ∨ I.T.par x ∈ Δ.Zg' pr := by
      intro w hw hxw
      rcases up_att_par hxw hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Finset.mem_filter.mpr ⟨hpn, w, hw, Or.inl h'⟩)
    have res : I.T.par x ∈ Co.hullV ∨ I.T.par x ∈ Δ.Zg' pr := by
      rcases hxv with hxv | ⟨hhang, rfl | hpv⟩
      · exact hup v hv hxv
      · exact hup x hv (self_mem_up_att hhang.1 hhang.2)
      · by_cases hvH : v ∈ Co.hullV
        · exact Or.inl (hpv ▸ hvH)
        · right
          rw [hpv] at hpn hp ⊢
          exact Finset.mem_filter.mpr ⟨hpn, v, hv, Or.inl (self_mem_up_att hp hvH)⟩
    rcases res with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inr h')
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    rcases up_att_par hxv hp with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpn, v, hv, h'⟩)

end MTSPS8E
end ASM53


section ASM54
-- from Solutions.S8.A_Frag

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

section Contracted
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) (Δ : CellDec Co)

lemma d_nonneg (x y : Fin n) : 0 ≤ I.d x y := by
  have h := I.hd.2.2 x y x
  rw [(I.hd.1 x x).mpr rfl, I.symm y x] at h
  linarith

end Contracted

end MTSPS8E

end ASM54


section ASM56
-- from Solutions.S8.F_Frag

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

lemma fr_tedge {a b : Fin n} (h : s(a, b) ∈ I.E) : I.T.par a = b ∨ I.T.par b = a := by
  rw [← I.hTE] at h
  obtain ⟨x, -, hx⟩ := MTSP811E.mem_edges.mp h
  rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rfl
  · right; rfl

lemma fr_core_hull {x : Fin n} (hx : Co.CoreVertex x) : x ∈ Co.hullV ∨ x = I.T.root := by
  by_cases hxr : x = I.T.root
  · exact Or.inr hxr
  left
  rcases hx with hxS | ⟨e, he, hxe⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ _⟩,
      mem_hull_of_anc root_mem_SN (Finset.mem_union_left _ hxS) (mem_anc.mpr ⟨hxr, isAnc_refl x⟩)⟩
  · have heE : e ∈ MTSP811E.edges I.T := I.hTE ▸ Finset.filter_subset _ _ he
    obtain ⟨y, hy, rfl⟩ := MTSP811E.mem_edges.mp heE
    have hyH : y ∈ Co.hullV := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩,
      hull_mono (I := I) Finset.subset_union_left he⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hyH
    · exact hullV_up hyH hxr

lemma fr_hullV_anc {x y : Fin n} (hy : y ∈ Co.hullV) (hxy : I.T.IsAnc x y) (hx : x ≠ I.T.root) :
    x ∈ Co.hullV :=
  mem_of_upClosed (fun _ hz hp => hullV_up hz hp) hy hxy hx

section Contracted
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) (Δ : CellDec Co)

lemma hullV_sub_H {x : Fin n} (hx : x ∈ Co.hullV) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

lemma Zc_sub_H {x : Fin n} (hx : x ∈ Δ.Zc) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))

lemma Zg'_sub_H {x : Fin n} (hx : x ∈ Δ.Zg' pr) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_right _ hx)

lemma Zreg_sub_H {x : Fin n} (hx : x ∈ Δ.Zreg pr) : x ∈ Δ.H pr :=
  Finset.mem_union_right _ hx

lemma mem_nr {x : Fin n} (hx : x ≠ I.T.root) : x ∈ I.nr := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩

lemma mem_Zc_of_cell_ne {x v : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Co.hullV) (hxv : I.T.IsAnc x v)
    (hc : Δ.cellOf v ≠ Δ.cellOf x) : x ∈ Δ.Zc := by
  have key : ∀ u, I.T.IsAnc x u → Δ.cellOf u ≠ Δ.cellOf x →
      ∃ y, I.T.IsAnc x y ∧ Δ.cellOf y ≠ Δ.cellOf (I.T.par y) := by
    refine up_induction x (fun h => absurd rfl h) ?_
    intro u hxu _ ih hu
    by_cases hp : Δ.cellOf u = Δ.cellOf (I.T.par u)
    · exact ih (hp ▸ hu)
    · exact ⟨u, hxu, hp⟩
  obtain ⟨y, hxy, hy⟩ := key v hxv hc
  have hyr : y ≠ I.T.root := by
    rintro rfl; exact hx (eq_root_of_isAnc_root hxy)
  have hyH : y ∉ Co.hullV := fun h => hxH (fr_hullV_anc h hxy hx)
  refine Finset.mem_filter.mpr ⟨mem_nr hx, y, ⟨⟨hyr, hyH⟩, hy⟩, mem_up.mpr ⟨hx, hxy, fun h => ?_⟩⟩
  rcases att_mem (T := I.T) Co.hullV y with h' | h'
  · exact hxH (fr_hullV_anc h' h hx)
  · rw [Core.att, h'] at h; exact hx (eq_root_of_isAnc_root h)

lemma notH_hullV {x : Fin n} (hxH : x ∉ Δ.H pr) : x ∉ Co.hullV := fun h => hxH (hullV_sub_H pr Δ h)

lemma notH_cell {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) :
    Δ.cellOf x = Δ.cellOf (I.T.par x) := by
  by_contra h
  exact hxH (Zc_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, ⟨⟨hx, notH_hullV pr Δ hxH⟩, h⟩,
    self_mem_up_att hx (notH_hullV pr Δ hxH)⟩))

lemma notH_iff {x : Fin n} (hx : x ∈ I.nr) :
    x ∉ Δ.H pr ↔ (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr ∧ Δ.Contracted pr (Δ.cell x)) := by
  have hxr : x ≠ I.T.root := Finset.ne_of_mem_erase hx
  constructor
  · intro hxH
    refine ⟨⟨hxr, notH_hullV pr Δ hxH⟩, fun h => hxH (Zc_sub_H pr Δ h), fun h => hxH (Zg'_sub_H pr Δ h),
      ?_⟩
    by_contra hc
    exact hxH (Zreg_sub_H pr Δ (Finset.mem_filter.mpr
      ⟨hx, x, hc, self_mem_up_att hxr (notH_hullV pr Δ hxH)⟩))
  · rintro ⟨⟨-, hxh⟩, hzc, hzg, hc⟩ hxH
    simp only [CellDec.H, Finset.mem_union] at hxH
    rcases hxH with ((h | h) | h) | h
    · exact hxh h
    · exact hzc h
    · exact hzg h
    · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
      have hxv' : I.T.IsAnc x v := (mem_up.mp hxv).2.1
      have hne : Δ.cellOf v ≠ Δ.cellOf x := by
        intro e
        apply hv
        have : Δ.cell v = Δ.cell x := Subtype.ext e
        rw [this]; exact hc
      exact hzc (mem_Zc_of_cell_ne Δ hxr hxh hxv' hne)

theorem H_weight_pf : ∑ x ∈ I.nr \ Δ.H pr, Cm.ws x =
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) := by
  have hRG : ∀ P, Δ.RP Cm P - Δ.GPcon pr Cm P = ∑ x ∈ I.nr,
      if (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = P then Cm.ws x else 0 := by
    intro P
    unfold CellDec.RP CellDec.GPcon
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : Co.Hanging x <;> by_cases h2 : x ∈ Δ.Zc <;> by_cases h3 : x ∈ Δ.Zg' pr <;>
      by_cases h4 : Δ.cell x = P <;> simp [h1, h2, h3, h4]
  simp_rw [hRG]
  rw [Finset.sum_comm]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hiff := notH_iff pr Δ hx
  by_cases hc : Δ.Contracted pr (Δ.cell x)
  · rw [Finset.sum_eq_single_of_mem (Δ.cell x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      (fun P _ hP => if_neg (by rintro ⟨-, hP'⟩; exact hP hP'.symm))]
    by_cases hA : Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr
    · rw [if_pos (show (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = Δ.cell x from ⟨hA, rfl⟩),
        if_pos (show x ∉ Δ.H pr from hiff.mpr ⟨hA.1, hA.2.1, hA.2.2, hc⟩)]
    · rw [if_neg (show ¬ ((Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = Δ.cell x) from
          fun h => hA h.1),
        if_neg (show ¬ (x ∉ Δ.H pr) from fun h => hA ⟨(hiff.mp h).1, (hiff.mp h).2.1, (hiff.mp h).2.2.1⟩)]
  · rw [Finset.sum_eq_zero (fun P hP => if_neg (by
        rintro ⟨-, hP'⟩; exact hc (hP' ▸ (Finset.mem_filter.mp hP).2))),
      if_neg (show ¬ (x ∉ Δ.H pr) from fun h => hc (hiff.mp h).2.2.2)]

end Contracted

end MTSPS8E

end ASM56


section ASM57
-- from Solutions.S8.D_Claims

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

lemma port_mem_ports (Δ : CellDec Co) {P : Δ.Idx} {p : Fin Co.m} (h : Δ.Port P p) : p ∈ Δ.ports := by
  obtain ⟨hp, R, hR, hRP, hpR⟩ := (Δ.port_iff P p).mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.1, P.2, R, hR, Ne.symm hRP, hp, hpR⟩

noncomputable def ballCnt (Δ : CellDec Co) (ρ : ℝ) (v : Fin n) : ℝ :=
  ((Δ.ports.filter (fun p => Co.C.dist (Co.q v) p ≤ ρ)).card : ℝ)

lemma ballCnt_nonneg (Δ : CellDec Co) (ρ : ℝ) (v : Fin n) : 0 ≤ ballCnt Δ ρ v := Nat.cast_nonneg _

lemma one_le_ballCnt (Δ : CellDec Co) {ρ : ℝ} {v : Fin n} {P : Δ.Idx} {p : Fin Co.m} (hp : Δ.Port P p)
    (hd : Co.C.dist (Co.q v) p ≤ ρ) : 1 ≤ ballCnt Δ ρ v := by
  unfold ballCnt
  have : 0 < (Δ.ports.filter (fun p => Co.C.dist (Co.q v) p ≤ ρ)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨port_mem_ports Δ hp, hd⟩⟩
  exact_mod_cast this

lemma avg_ballCnt {Ω : Type} [Fintype Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρℓ : 2 * ρ < ℓ) (v : Fin n) :
    avg (fun ω => ballCnt (dec ω) ρ v) ≤ 6 * ρ / ℓ + δ :=
  hPD.pd_ball (Co.q v) ρ hρ hρℓ

lemma avg_sum_ballCnt {Ω : Type} [Fintype Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρℓ : 2 * ρ < ℓ) (g : Fin n → Fin n) :
    avg (fun ω => ∑ v, ballCnt (dec ω) ρ (g v)) ≤ n * (6 * ρ / ℓ + δ) := by
  rw [avg_sum]
  calc ∑ v, avg (fun ω => ballCnt (dec ω) ρ (g v)) ≤ ∑ _v : Fin n, (6 * ρ / ℓ + δ) :=
        Finset.sum_le_sum fun v _ => avg_ballCnt dec hPD hρ hρℓ (g v)
    _ = n * (6 * ρ / ℓ + δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma card_filter_le_sum {X : Type*} [Fintype X] (Pd : X → Prop) (N : X → ℝ) (hN : ∀ x, 0 ≤ N x)
    (h : ∀ x, Pd x → 1 ≤ N x) : ((Finset.univ.filter Pd).card : ℝ) ≤ ∑ x, N x := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · simpa using h x hx
  · simpa using hN x

lemma ws_nonneg_nr (Cm : Cmp I Co) {x : Fin n} (hx : x ∈ I.nr) : 0 ≤ Cm.ws x :=
  (ws_bounds Cm x (Finset.ne_of_mem_erase hx)).1

lemma ws_le_r_of_hanging (Cm : Cmp I Co) {x : Fin n} (hx : Co.Hanging x) : Cm.ws x ≤ Co.r := by
  have hmem := self_mem_up_att (Co := Co) hx.1 hx.2
  refine le_trans ?_ (height_le_pf Cm x)
  exact Finset.single_le_sum (f := Cm.ws) (fun y hy => (ws_bounds Cm y (mem_up.mp hy).1).1) hmem

lemma sum_le_of_cover (Cm : Cmp I Co) (A V : Finset (Fin n))
    (hcov : ∀ x ∈ A, ∃ v ∈ V, x ∈ I.T.up (Co.att v) v) :
    ∑ x ∈ A, Cm.ws x ≤ Co.r * (V.card : ℝ) := by
  have hsub : A ⊆ V.biUnion (fun v => I.T.up (Co.att v) v) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩
  have hnn : ∀ y ∈ V.biUnion (fun v => I.T.up (Co.att v) v), 0 ≤ Cm.ws y := by
    intro y hy
    obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
    exact (ws_bounds Cm y (mem_up.mp hyx).1).1
  calc ∑ x ∈ A, Cm.ws x ≤ ∑ x ∈ V.biUnion (fun v => I.T.up (Co.att v) v), Cm.ws x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hnn y hy
    _ ≤ ∑ v ∈ V, ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y := sum_biUnion_le' _ _ _ hnn
    _ ≤ ∑ _v ∈ V, Co.r := Finset.sum_le_sum fun v _ => height_le_pf Cm v
    _ = Co.r * (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_cells_filter (Δ : CellDec Co) (c : Fin n → Prop) (g : Fin n → ℝ) :
    ∑ P : Δ.Idx, ∑ x ∈ I.nr.filter (fun x => c x ∧ Δ.cell x = P), g x = ∑ x ∈ I.nr.filter c, g x := by
  rw [← Finset.sum_fiberwise (I.nr.filter c) Δ.cell g]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.filter_filter]

section Regular
variable (Cm : Cmp I Co) (pr : Par)

lemma sum_GPreg_le (Δ : CellDec Co) :
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), Δ.GPreg pr Cm P ≤
      Co.r * ∑ v, ballCnt Δ (6 * Co.r) v := by
  have hnn : ∀ P, 0 ≤ Δ.GPreg pr Cm P := fun P =>
    Finset.sum_nonneg fun x hx => ws_nonneg_nr Cm (Finset.mem_filter.mp hx).1
  have h1 : ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), Δ.GPreg pr Cm P ≤
      ∑ P, Δ.GPreg pr Cm P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => hnn P
  have h2 : ∑ P, Δ.GPreg pr Cm P =
      ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr), Cm.ws x := by
    convert sum_cells_filter Δ (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr) Cm.ws using 1
    · refine Finset.sum_congr rfl fun P _ => ?_
      unfold CellDec.GPreg
      congr 1
      ext x; simp only [Finset.mem_filter, and_assoc]
    · congr 1; ext x; simp only [Finset.mem_filter]
  have h3 : ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr), Cm.ws x ≤
      Co.r * ((Finset.univ.filter (fun v => Δ.GuardedReg pr v)).card : ℝ) := by
    refine sum_le_of_cover Cm _ _ fun x hx => ?_
    obtain ⟨-, -, -, hZ⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp hZ
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hxv⟩
  have h4 : ((Finset.univ.filter (fun v => Δ.GuardedReg pr v)).card : ℝ) ≤
      ∑ v, ballCnt Δ (6 * Co.r) v :=
    card_filter_le_sum _ _ (ballCnt_nonneg Δ _) fun v hv => by
      obtain ⟨-, p, hp, hd⟩ := hv
      exact one_le_ballCnt Δ hp hd
  have hr := Co.hr.le
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hr

theorem claim_8_4_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P) ≤
      n * Co.r * (36 * Co.r / pr.ℓ + δ) := by
  have hr := Co.hr
  have h1 := avg_mono (fun ω => sum_GPreg_le Cm pr (dec ω))
  rw [avg_smul] at h1
  have h2 := avg_sum_ballCnt dec hPD (ρ := 6 * Co.r) (by linarith) (by linarith [hok.h12]) id
  simp only [id] at h2
  have e : 6 * (6 * Co.r) / pr.ℓ = 36 * Co.r / pr.ℓ := by ring
  rw [e] at h2
  calc _ ≤ _ := h1
    _ ≤ Co.r * (n * (36 * Co.r / pr.ℓ + δ)) := mul_le_mul_of_nonneg_left h2 hr.le
    _ = _ := by ring

end Regular

section Contracted
variable (Cm : Cmp I Co) (pr : Par)

lemma sum_GPcon_le (Δ : CellDec Co) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.GPcon pr Cm P ≤
      Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) v + Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) v +
        Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) (I.T.par v) := by
  have hr := Co.hr.le
  set Gd := Finset.univ.filter (fun v => Δ.GuardedCon pr v) with hGd
  have hnn : ∀ P, 0 ≤ Δ.GPcon pr Cm P := fun P =>
    Finset.sum_nonneg fun x hx => ws_nonneg_nr Cm (Finset.mem_filter.mp hx).1
  have h1 : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.GPcon pr Cm P ≤
      ∑ P, Δ.GPcon pr Cm P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => hnn P
  set A := I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr) with hA
  have h2 : ∑ P, Δ.GPcon pr Cm P = ∑ x ∈ A, Cm.ws x := by
    convert sum_cells_filter Δ (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr) Cm.ws using 1
    · refine Finset.sum_congr rfl fun P _ => ?_
      unfold CellDec.GPcon
      congr 1
      ext x; simp only [Finset.mem_filter, and_assoc]
    · congr 1; ext x; simp only [Finset.mem_filter, A]

  set A1 := A.filter (fun x => ∃ v ∈ Gd, x ∈ I.T.up (Co.att v) v)
  set A2 := A.filter (fun x => ¬ ∃ v ∈ Gd, x ∈ I.T.up (Co.att v) v)
  have hsplit : ∑ x ∈ A, Cm.ws x = ∑ x ∈ A1, Cm.ws x + ∑ x ∈ A2, Cm.ws x :=
    (Finset.sum_filter_add_sum_filter_not A _ _).symm
  have hA1 : ∑ x ∈ A1, Cm.ws x ≤ Co.r * (Gd.card : ℝ) :=
    sum_le_of_cover Cm _ _ fun x hx => (Finset.mem_filter.mp hx).2
  have hA2 : ∑ x ∈ A2, Cm.ws x ≤
      ∑ x, ((if x ∈ Gd then Co.r else 0) + (if I.T.par x ∈ Gd then Co.r else 0)) := by
    have hA2nr : A2 ⊆ I.nr := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A2)
      fun x _ _ => by positivity)
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hxA, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hhang, -, hZ⟩ := Finset.mem_filter.mp hxA
    obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp hZ
    have hvG : v ∈ Gd := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hle := ws_le_r_of_hanging Cm hhang
    rcases hxv with hxv | ⟨-, rfl | hpv⟩
    · exact absurd ⟨v, hvG, hxv⟩ hnot
    · rw [if_pos hvG]
      have : 0 ≤ (if I.T.par x ∈ Gd then Co.r else 0) := by positivity
      linarith
    · rw [if_pos (show I.T.par x ∈ Gd from hpv ▸ hvG)]
      have : 0 ≤ (if x ∈ Gd then Co.r else 0) := by positivity
      linarith
  have hcnt : ∀ g : Fin n → Fin n,
      ∑ x, (if g x ∈ Gd then Co.r else 0) ≤ Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) (g v) := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · obtain ⟨-, -, p, hp, hd⟩ := Finset.mem_filter.mp hx
      have := one_le_ballCnt Δ hp hd
      nlinarith
    · exact mul_nonneg hr (ballCnt_nonneg _ _ _)
  have hGd : (Gd.card : ℝ) ≤ ∑ v, ballCnt Δ (pr.lam * Co.r) v :=
    card_filter_le_sum _ _ (ballCnt_nonneg Δ _) fun v hv => by
      obtain ⟨-, p, hp, hd⟩ := hv
      exact one_le_ballCnt Δ hp hd
  have hc1 := hcnt id
  have hc2 := hcnt I.T.par
  simp only [id] at hc1
  rw [Finset.sum_add_distrib] at hA2
  have := mul_le_mul_of_nonneg_left hGd hr
  linarith

theorem claim_8_12_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).GPcon pr Cm P) ≤
      3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) := by
  have hr := Co.hr
  have hρ : 0 ≤ pr.lam * Co.r := by nlinarith [hok.hlam]
  have hρℓ : 2 * (pr.lam * Co.r) < pr.ℓ := by nlinarith [hok.h2lam]
  have h1 := avg_mono (fun ω => sum_GPcon_le Cm pr (dec ω))
  rw [avg_add, avg_add, avg_smul, avg_smul] at h1
  have h2 := avg_sum_ballCnt dec hPD hρ hρℓ id
  have h3 := avg_sum_ballCnt dec hPD hρ hρℓ I.T.par
  simp only [id] at h2
  have e : 6 * (pr.lam * Co.r) / pr.ℓ = 6 * pr.lam * Co.r / pr.ℓ := by ring
  rw [e] at h2 h3
  have h2' := mul_le_mul_of_nonneg_left h2 hr.le
  have h3' := mul_le_mul_of_nonneg_left h3 hr.le
  nlinarith

end Contracted

theorem claim_8_15_pf (pr : Par) {δ : ℝ} (hok : ParOK Co pr δ) {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dec : Ω → CellDec Co) {βbuf κ : ℝ} (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (ω : Ω) :
    ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wP P ≤
      2 * I.M / pr.Q + βbuf + n * pr.ℓ / pr.na := by
  set Δ := dec ω with hΔ
  have hℓ := hok.hℓ
  have hQ := hok.hQ
  have hna := hok.hna
  have hw0 : ∀ P, 0 ≤ Δ.wP P := fun P =>
    Finset.sum_nonneg fun g hg => Co.C.w_nonneg g (mem_edgeFinset.mp (Finset.mem_filter.mp hg).1)
  set B1 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∈ Δ.buffer)
  set B2 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∉ Δ.buffer ∧ pr.na ≤ (Δ.pop P : ℝ))
  set B3 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∉ Δ.buffer ∧ ¬ pr.na ≤ (Δ.pop P : ℝ) ∧
    pr.Q * pr.ℓ < Δ.mPc P)
  have hsplit : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.wP P ≤
      ∑ P ∈ B1, Δ.wP P + ∑ P ∈ B2, Δ.wP P + ∑ P ∈ B3, Δ.wP P := by
    simp only [B1, B2, B3, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    have := hw0 P
    unfold CellDec.Contracted
    by_cases h1 : P.1 ∈ Δ.buffer
    · simp only [h1, true_or, if_true, not_true, false_and, if_false]; linarith
    · by_cases h2 : pr.na ≤ (Δ.pop P : ℝ)
      · simp only [h1, h2, true_or, or_true, if_true, not_false_eq_true, true_and, if_false,
          not_true, false_and]; linarith
      · simp only [h1, h2, false_or, not_false_eq_true, true_and, if_false]
        split_ifs <;> linarith

  have hb1 : ∑ P ∈ B1, Δ.wP P ≤ βbuf := hPD.buf_len ω

  have hb2 : ∑ P ∈ B2, Δ.wP P ≤ n * pr.ℓ / pr.na := by
    have hle : ∑ P ∈ B2, Δ.wP P ≤ (B2.card : ℝ) * pr.ℓ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun P hP => hPD.int_len ω P (Finset.mem_filter.mp hP).2.1
    have hpop : ∑ P, (Δ.pop P : ℝ) = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset Δ.Idx)) (f := Δ.cell) (fun _ _ => Finset.mem_univ _)
      have h' : ∑ P, Δ.pop P = n := by
        simpa [CellDec.pop, CellDec.VP] using this.symm
      rw [← Nat.cast_sum, h']
    have hcard : (B2.card : ℝ) * pr.na ≤ n := by
      rw [← hpop, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _P ∈ B2, pr.na ≤ ∑ P ∈ B2, (Δ.pop P : ℝ) :=
            Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2.2
        _ ≤ ∑ P, (Δ.pop P : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ => Nat.cast_nonneg _
    have hc : (B2.card : ℝ) ≤ n / pr.na := (le_div_iff₀ hna).mpr hcard
    calc _ ≤ (B2.card : ℝ) * pr.ℓ := hle
      _ ≤ n / pr.na * pr.ℓ := mul_le_mul_of_nonneg_right hc hℓ.le
      _ = n * pr.ℓ / pr.na := by ring

  have hb3 : ∑ P ∈ B3, Δ.wP P ≤ 2 * I.M / pr.Q := by
    have hS : ∀ P ∈ B3, ∃ v, Δ.cell v ≠ P := by
      intro P hP
      obtain ⟨-, hpop, -⟩ := (Finset.mem_filter.mp hP).2
      by_contra hall
      push Not at hall
      have hV : Δ.VP P = Finset.univ := by
        ext v; simp [CellDec.VP, hall v]
      have : (Δ.pop P : ℝ) = n := by
        unfold CellDec.pop; rw [hV, Finset.card_univ, Fintype.card_fin]
      exact hpop (this ▸ hok.hnan)
    have hPM := MTSPPME.sum_mP_le_two_mul_MST I.d Co.C Co.q Δ.nodes Δ.cell Δ.hconn' Δ.hedge' Δ.hcell'
      Co.hq I.hE B3 hS
    have hTW : DoublingMST.treeWeight I.d I.E ≤ I.M := I.treeWeight_le_M
    have hle : ∀ P ∈ B3, Δ.wP P ≤ Δ.mPc P / pr.Q := by
      intro P hP
      obtain ⟨hb, -, hm⟩ := (Finset.mem_filter.mp hP).2
      rw [le_div_iff₀ hQ]
      have := hPD.int_len ω P hb
      nlinarith
    calc ∑ P ∈ B3, Δ.wP P ≤ ∑ P ∈ B3, Δ.mPc P / pr.Q := Finset.sum_le_sum hle
      _ = (∑ P ∈ B3, Δ.mPc P) / pr.Q := (Finset.sum_div _ _ _).symm
      _ ≤ 2 * I.M / pr.Q := by
          apply div_le_div_of_nonneg_right _ hQ.le
          unfold CellDec.mPc
          linarith
  linarith

end MTSPS8E

end ASM57


section ASM58
-- from Solutions.S8.D_Claim87

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

lemma wt_dist_cons {m : ℕ} (C : WeightedTree (Fin m)) {z z' p : Fin m} (h : C.G.Adj z z')
    (W' : C.G.Walk z' p) (hW : (Walk.cons h W').IsPath) :
    C.dist z p = C.w s(z, z') + C.dist z' p := by
  have e1 : C.path z p = Walk.cons h W' :=
    (C.isTree.existsUnique_path z p).unique (MTSPGLE.WT.path_isPath C z p) hW
  have e2 : C.path z' p = W' :=
    (C.isTree.existsUnique_path z' p).unique (MTSPGLE.WT.path_isPath C z' p) hW.of_cons
  unfold WeightedTree.dist
  rw [e1, e2]
  simp [KServer.walkWeight]

lemma guard_aux {m : ℕ} (C : WeightedTree (Fin m)) (μ R : ℝ) (hmesh : ∀ f ∈ C.G.edgeSet, C.w f ≤ μ)
    (p : Fin m) : ∀ {z : Fin m} (W : C.G.Walk z p), W.IsPath →
    min (C.dist z p) (R - μ) ≤
      (W.edges.map (fun e => if ∀ y ∈ e, C.dist y p ≤ R then C.w e else 0)).sum := by
  intro z W
  induction W with
  | nil =>
    intro _
    simp only [Walk.edges_nil, List.map_nil, List.sum_nil, MTSPGLE.WT.dist_self]
    exact min_le_left _ _
  | @cons z z' p h W' ih =>
    intro hW
    have ih' := ih hW.of_cons
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, wt_dist_cons C h W' hW]
    have hmem : s(z, z') ∈ C.G.edgeSet := (SimpleGraph.mem_edgeSet _).mpr h
    have ha0 := C.w_nonneg _ hmem
    have haμ := hmesh _ hmem
    set a := C.w s(z, z')
    set D' := C.dist z' p
    split_ifs with hc
    · rcases le_total D' (R - μ) with h1 | h1
      · rw [min_eq_left h1] at ih'
        linarith [min_le_left (a + D') (R - μ)]
      · rw [min_eq_right h1] at ih'
        linarith [min_le_right (a + D') (R - μ)]
    · have hgt : R < a + D' := by
        push Not at hc
        obtain ⟨y, hy, hyR⟩ := hc
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · rwa [wt_dist_cons C h W' hW] at hyR
        · linarith
      have h1 : R - μ ≤ D' := by linarith
      rw [min_eq_right h1] at ih'
      linarith [min_le_right (a + D') (R - μ)]

lemma guardSeg_weight_ge (Δ : CellDec Co) (P : Δ.Idx) {z p : Fin Co.m}
    (hz : z ∈ Δ.nodes P) (hp : p ∈ Δ.nodes P) :
    min (Co.C.dist z p) (6 * Co.r - Co.μ) ≤ ∑ f ∈ Δ.guardSeg P p, Co.C.w f := by
  have hW := MTSPGLE.WT.path_isPath Co.C z p
  have h1 := guard_aux Co.C Co.μ (6 * Co.r) Co.hmesh p (Co.C.path z p) hW
  rw [← List.sum_toFinset _ hW.isTrail.edges_nodup, ← Finset.sum_filter] at h1
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    have he1' : e ∈ (Co.C.path z p).edges := List.mem_toFinset.mp he1
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((Co.C.path z p).edges_subset_edgeSet he1'),
      MTSPGLE.path_inside Co.C Δ.nodes Δ.hconn' hz hp e he1', he2⟩
  · intro e he _
    exact Co.C.w_nonneg e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)

section C87
variable (Cm : Cmp I Co) (pr : Par)

noncomputable def bW (f : Sym2 (Fin Co.m)) : ℝ := Co.C.w f - Cm.Cs.w f

noncomputable def edgeCnt (Δ : CellDec Co) (f : Sym2 (Fin Co.m)) : ℝ :=
  ((Δ.ports.filter (fun p => Co.C.dist f.out.1 p ≤ 6 * Co.r)).card : ℝ)

lemma bW_nonneg {f : Sym2 (Fin Co.m)} (hf : f ∈ Co.C.G.edgeFinset) : 0 ≤ bW Cm f := by
  have := Cm.hCsle f (mem_edgeFinset.mp hf); unfold bW; linarith

noncomputable def XP (Δ : CellDec Co) (P : Δ.Idx) : ℝ :=
  ∑ f ∈ Co.C.G.edgeFinset.filter (MTSPGLE.Inside Δ.nodes P), bW Cm f * edgeCnt Δ f

lemma XP_nonneg (Δ : CellDec Co) (P : Δ.Idx) : 0 ≤ XP Cm Δ P :=
  Finset.sum_nonneg fun _ hf =>
    mul_nonneg (bW_nonneg Cm (Finset.mem_filter.mp hf).1) (Nat.cast_nonneg _)

lemma mesh_nonneg (Δ : CellDec Co) (P : Δ.Idx) : 0 ≤ Co.μ := by
  obtain ⟨a, b, hab, -, -⟩ := Δ.hcellEdge' P
  have hmem : s(a, b) ∈ Co.C.G.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hab
  exact (Co.C.w_nonneg _ hmem).trans (Co.hmesh _ hmem)

lemma damaged_bound {δ : ℝ} (hok : ParOK Co pr δ) (Δ : CellDec Co) (P : Δ.Idx)
    (h86 : ¬ Δ.Contracted pr P → Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P) (hD : Δ.Damaged pr Cm P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ pr.Q * pr.ℓ / (3 * Co.r - Co.μ) * XP Cm Δ P := by
  obtain ⟨hreg, p, hp, hCs⟩ := hD
  have hμ3 : 0 < 3 * Co.r - Co.μ := by linarith [hok.hμ]
  have hc : 0 ≤ pr.Q * pr.ℓ / (3 * Co.r - Co.μ) := by
    have := hok.hQ; have := hok.hℓ; positivity
  by_cases hall : ∀ v, Δ.cell v = P → Δ.GuardedReg pr v
  ·
    have heq : Δ.RP Cm P = Δ.GPreg pr Cm P := by
      unfold CellDec.RP CellDec.GPreg
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hh, hz, hc⟩
        exact ⟨hx, hh, hz, Finset.mem_filter.mpr ⟨hx, x, hall x hc, self_mem_up_att hh.1 hh.2⟩, hc⟩
      · rintro ⟨hx, hh, hz, -, hc⟩
        exact ⟨hx, hh, hz, hc⟩
    rw [heq, sub_self]
    exact mul_nonneg hc (XP_nonneg Cm Δ P)
  · push Not at hall
    obtain ⟨v, hv, hng⟩ := hall
    have hfar : 6 * Co.r < Co.C.dist (Co.q v) p := by
      by_contra hle
      push Not at hle
      exact hng ⟨hv ▸ hreg, p, hv ▸ hp, hle⟩
    have hz : Co.q v ∈ Δ.nodes P := hv ▸ Δ.hcell' v
    have hpP : p ∈ Δ.nodes P := hp.1
    have hμ0 := mesh_nonneg Δ P
    have hseg := guardSeg_weight_ge Δ P hz hpP
    rw [min_eq_right (by linarith)] at hseg
    have hB : 3 * Co.r - Co.μ ≤ ∑ f ∈ Δ.guardSeg P p, bW Cm f := by
      unfold bW; rw [Finset.sum_sub_distrib]; linarith
    have hBX : ∑ f ∈ Δ.guardSeg P p, bW Cm f ≤ XP Cm Δ P := by
      unfold XP
      calc ∑ f ∈ Δ.guardSeg P p, bW Cm f ≤ ∑ f ∈ Δ.guardSeg P p, bW Cm f * edgeCnt Δ f := by
            refine Finset.sum_le_sum fun f hf => ?_
            obtain ⟨hfE, -, hfd⟩ := Finset.mem_filter.mp hf
            have h1 : 1 ≤ edgeCnt Δ f := by
              unfold edgeCnt
              have : 0 < (Δ.ports.filter (fun p => Co.C.dist f.out.1 p ≤ 6 * Co.r)).card :=
                Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
                  ⟨port_mem_ports Δ hp, hfd _ (Sym2.out_fst_mem f)⟩⟩
              exact_mod_cast this
            have := bW_nonneg Cm hfE
            nlinarith
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f hf _ =>
              mul_nonneg (bW_nonneg Cm (Finset.mem_filter.mp hf).1) (Nat.cast_nonneg _)
            intro f hf
            obtain ⟨hfE, hfI, -⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨hfE, hfI⟩
    have hm : Δ.RP Cm P - Δ.GPreg pr Cm P ≤ pr.Q * pr.ℓ := by
      refine (h86 hreg).trans ?_
      by_contra hlt
      push Not at hlt
      exact hreg (Or.inr (Or.inr hlt))
    have hQl : 0 ≤ pr.Q * pr.ℓ := by have := hok.hQ; have := hok.hℓ; positivity
    calc _ ≤ pr.Q * pr.ℓ := hm
      _ = pr.Q * pr.ℓ / (3 * Co.r - Co.μ) * (3 * Co.r - Co.μ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB.trans hBX) hc

theorem claim_8_7_pf
    (h86 : ∀ (Δ : CellDec Co) (P : Δ.Idx), ¬ Δ.Contracted pr P → Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) ≤ pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by
  set c := pr.Q * pr.ℓ / (3 * Co.r - Co.μ) with hcdef
  have hμ3 : 0 < 3 * Co.r - Co.μ := by linarith [hok.hμ]
  have hc : 0 ≤ c := by have := hok.hQ; have := hok.hℓ; positivity
  have hr := Co.hr

  have h1 : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
      ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P) ≤
      c * ∑ f ∈ Co.C.G.edgeFinset, bW Cm f * edgeCnt (dec ω) f := by
    intro ω
    calc _ ≤ ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P), c * XP Cm (dec ω) P :=
          Finset.sum_le_sum fun P hP =>
            damaged_bound Cm pr hok (dec ω) P (h86 (dec ω) P) (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P, c * XP Cm (dec ω) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
            mul_nonneg hc (XP_nonneg Cm (dec ω) P)
      _ = c * ∑ f ∈ Co.C.G.edgeFinset, bW Cm f * edgeCnt (dec ω) f := by
          rw [← Finset.mul_sum]; unfold XP
          rw [sum_inside (dec ω) (fun f => bW Cm f * edgeCnt (dec ω) f)]
  have h2 := avg_mono h1
  rw [avg_smul, avg_sum] at h2
  have h3 : ∀ f ∈ Co.C.G.edgeFinset, avg (fun ω => bW Cm f * edgeCnt (dec ω) f) ≤
      bW Cm f * (36 * Co.r / pr.ℓ + δ) := by
    intro f hf
    rw [avg_smul]
    refine mul_le_mul_of_nonneg_left ?_ (bW_nonneg Cm hf)
    have := hPD.pd_ball f.out.1 (6 * Co.r) (by linarith) (by linarith [hok.h12])
    have e : 6 * (6 * Co.r) / pr.ℓ = 36 * Co.r / pr.ℓ := by ring
    rw [e] at this
    exact this
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.sum_mul] at h4
  have hwB : ∑ f ∈ Co.C.G.edgeFinset, bW Cm f = Cm.wB := by
    unfold bW Cmp.wB; rw [Finset.sum_sub_distrib]
  rw [hwB] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  have e : c * (Cm.wB * (36 * Co.r / pr.ℓ + δ)) = pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by
    rw [hcdef]; unfold cDam; ring
  linarith

end C87

end MTSPS8E

end ASM58


section ASM59
-- from Solutions.S8.E_C86

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

namespace CellDec
variable (Δ : CellDec Co) (pr : Par)

noncomputable def Surv (P : Δ.Idx) : Finset (Fin n) :=
  I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P)

noncomputable def SA (P : Δ.Idx) (v : Fin n) : Finset (Fin n) := (I.T.anc v).filter (· ∈ Δ.Surv pr P)

end CellDec

lemma ws_nonneg' (Cm : Cmp I Co) {y : Fin n} (hy : y ≠ I.T.root) : 0 ≤ Cm.ws y :=
  (ws_bounds Cm y hy).1

lemma hullV_anc {a y : Fin n} (ha : a ∈ Co.hullV ∨ a = I.T.root) (hy : y ∈ I.T.anc a) :
    y ∈ Co.hullV := by
  rw [mem_anc] at hy
  rcases ha with ha | rfl
  · exact mem_of_upClosed (fun _ hx hp => hullV_up hx hp) ha hy.2 hy.1
  · exact absurd (eq_root_of_isAnc_root hy.2) hy.1

lemma anc_att_hullV {v y : Fin n} (hy : y ∈ I.T.anc (Co.att v)) : y ∈ Co.hullV :=
  hullV_anc (att_mem (T := I.T) Co.hullV v) hy

lemma mem_up_att_of_hanging {v y : Fin n} (hy : y ∈ I.T.anc v) (hh : y ∉ Co.hullV) :
    y ∈ I.T.up (Co.att v) v := by
  rw [mem_anc] at hy
  rw [mem_up]
  refine ⟨hy.1, hy.2, fun h => hh (anc_att_hullV (mem_anc.mpr ⟨hy.1, h⟩))⟩

lemma up_att_of_anc {x v y : Fin n} (hv : v ∈ I.T.up (Co.att x) x) (hyv : I.T.IsAnc y v)
    (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) : y ∈ I.T.up (Co.att x) x := by
  rw [mem_up] at hv ⊢
  exact ⟨hy, isAnc_trans hyv hv.2.1, fun h => hyH (anc_att_hullV (mem_anc.mpr ⟨hy, h⟩))⟩

lemma hanging_of_anc {y v : Fin n} (hyv : I.T.IsAnc y v) (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) :
    v ∉ Co.hullV := fun hv => hyH (mem_of_upClosed (fun _ hx hp => hullV_up hx hp) hv hyv hy)

lemma Zc_up (Δ : CellDec Co) {v y : Fin n} (hv : v ∈ Δ.Zc) (hyv : I.T.IsAnc y v) (hy : y ≠ I.T.root)
    (hyH : y ∉ Co.hullV) : y ∈ Δ.Zc := by
  obtain ⟨-, x, hx, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, x, hx,
    up_att_of_anc hvx hyv hy hyH⟩

lemma Zg_up (Δ : CellDec Co) (pr : Par) {v y : Fin n} (hv : v ∈ Δ.Zg pr) (hyv : I.T.IsAnc y v)
    (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) : y ∈ Δ.Zg pr := by
  obtain ⟨-, x, hx, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, x, hx,
    up_att_of_anc hvx hyv hy hyH⟩

section Surv
variable (Δ : CellDec Co) (pr : Par) (P : Δ.Idx)

lemma mem_Surv {x : Fin n} : x ∈ Δ.Surv pr P ↔
    x ≠ I.T.root ∧ Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P := by
  unfold CellDec.Surv
  rw [Finset.mem_filter, Inst.nr, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]

lemma mem_SA {v y : Fin n} : y ∈ Δ.SA pr P v ↔ y ∈ I.T.anc v ∧ y ∈ Δ.Surv pr P := by
  unfold CellDec.SA; rw [Finset.mem_filter]

lemma SA_sub_up (v : Fin n) : Δ.SA pr P v ⊆ I.T.up (Co.att v) v := by
  intro y hy
  rw [mem_SA] at hy
  exact mem_up_att_of_hanging hy.1 ((mem_Surv Δ pr P).mp hy.2).2.1.2

lemma SA_sub_anc (v : Fin n) : Δ.SA pr P v ⊆ I.T.anc v := Finset.filter_subset _ _

lemma SA_eq_empty_of_guarded {v : Fin n} (hv : Δ.GuardedReg pr v) : Δ.SA pr P v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  have hup := SA_sub_up Δ pr P v hy
  have hS := ((mem_SA Δ pr P).mp hy).2
  rw [mem_Surv] at hS
  exact hS.2.2.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hS.1, Finset.mem_univ _⟩, v, hv, hup⟩)

lemma sum_SA_le_r (Cm : Cmp I Co) (v : Fin n) : ∑ y ∈ Δ.SA pr P v, Cm.ws y ≤ Co.r :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (SA_sub_up Δ pr P v)
    (fun _ hy _ => ws_nonneg' Cm (mem_up.mp hy).1)) (height_le_pf Cm v)

lemma RP_sub_GP_eq (Cm : Cmp I Co) :
    Δ.RP Cm P - Δ.GPreg pr Cm P = ∑ x ∈ Δ.Surv pr P, Cm.ws x := by
  unfold CellDec.RP CellDec.GPreg CellDec.Surv
  rw [← Finset.sum_filter_add_sum_filter_not
    (I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P)) (fun x => x ∈ Δ.Zg pr),
    Finset.filter_filter, Finset.filter_filter]
  have e1 : I.nr.filter (fun x => (Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P) ∧ x ∈ Δ.Zg pr) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr ∧ Δ.cell x = P) :=
    Finset.filter_congr (fun x _ => by tauto)
  have e2 : I.nr.filter (fun x => (Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P) ∧ ¬ x ∈ Δ.Zg pr) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P) :=
    Finset.filter_congr (fun x _ => by tauto)
  rw [e1, e2]; ring

lemma SA_eq_empty_of_not_mem {v : Fin n} (hvP : Δ.cell v = P) (hv : v ∉ Δ.Surv pr P) :
    Δ.SA pr P v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  rw [mem_SA, mem_anc] at hy
  obtain ⟨⟨hyr, hyv⟩, hyS⟩ := hy
  rw [mem_Surv] at hyS
  have hyH : y ∉ Co.hullV := hyS.2.1.2
  have hvH : v ∉ Co.hullV := hanging_of_anc hyv hyr hyH
  have hvr : v ≠ I.T.root := fun h => hyr (by subst h; exact eq_root_of_isAnc_root hyv)
  apply hv
  rw [mem_Surv]
  refine ⟨hvr, ⟨hvr, hvH⟩, fun hc => hyS.2.2.1 (Zc_up Δ hc hyv hyr hyH),
    fun hg => hyS.2.2.2.1 (Zg_up Δ pr hg hyv hyr hyH), hvP⟩

lemma cellOf_const {y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) :
    ∀ k (w z : Fin n), I.T.par^[k] w = z → I.T.IsAnc y' z → Δ.cellOf z = Δ.cellOf w := by
  rw [mem_Surv] at hy'
  obtain ⟨hr, ⟨-, hH⟩, hZc, -, -⟩ := hy'
  intro k
  induction k with
  | zero => intro w z h _; simp only [Function.iterate_zero, id_eq] at h; rw [h]
  | succ k ih =>
    intro w z h hz
    have h' := isAnc_par_of_succ h
    rw [ih (I.T.par w) z h' hz]
    by_contra hne
    have hyw : I.T.IsAnc y' w := isAnc_trans hz ⟨k + 1, h⟩
    have hwr : w ≠ I.T.root := fun e => hr (by subst e; exact eq_root_of_isAnc_root hyw)
    have hwH : w ∉ Co.hullV := hanging_of_anc hyw hr hH
    have hcross : Δ.Crossing w := ⟨⟨hwr, hwH⟩, fun e => hne e.symm⟩
    apply hZc
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, w, hcross, ?_⟩
    exact up_att_of_anc (self_mem_up_att hwr hwH) hyw hr hH

lemma Surv_convex {y y' z : Fin n} (hy : y ∈ Δ.Surv pr P) (hy' : y' ∈ Δ.Surv pr P)
    (hzy : I.T.IsAnc z y) (hyz : I.T.IsAnc y' z) : z ∈ Δ.Surv pr P := by
  have hy'' := (mem_Surv Δ pr P).mp hy'
  obtain ⟨hr, ⟨-, hH⟩, hZc, hZg, -⟩ := hy''
  have hzr : z ≠ I.T.root := fun e => hr (by subst e; exact eq_root_of_isAnc_root hyz)
  have hzH : z ∉ Co.hullV := hanging_of_anc hyz hr hH
  rw [mem_Surv]
  refine ⟨hzr, ⟨hzr, hzH⟩, fun hc => hZc (Zc_up Δ hc hyz hr hH),
    fun hg => hZg (Zg_up Δ pr hg hyz hr hH), ?_⟩
  obtain ⟨k, hk⟩ := hzy
  have hc := cellOf_const Δ pr P hy' k y z hk hyz
  have hyP := ((mem_Surv Δ pr P).mp hy).2.2.2.2
  rw [← hyP]
  exact Subtype.ext hc

end Surv

section C86
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)

noncomputable def pth : Fin n ⊕ Fin Co.m → Finset (Fin n)
  | .inl v => Δ.SA pr P v
  | .inr _ => ∅

noncomputable def Pth : Sym2 (Fin n ⊕ Fin Co.m) → Finset (Fin n) :=
  Sym2.lift ⟨fun α β => symmDiff (pth pr Δ P α) (pth pr Δ P β), fun _ _ => symmDiff_comm _ _⟩

lemma walk_cut {F : SimpleGraph (Fin n ⊕ Fin Co.m)} (y : Fin n) :
    ∀ {α β} (_ : F.Walk α β), y ∈ pth pr Δ P α → y ∉ pth pr Δ P β →
      ∃ α' β', F.Adj α' β' ∧ y ∈ symmDiff (pth pr Δ P α') (pth pr Δ P β') := by
  intro α β w
  induction w with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a c b h w ih =>
    intro h1 h2
    by_cases hc : y ∈ pth pr Δ P c
    · exact ih hc h2
    · exact ⟨a, c, h, Finset.mem_symmDiff.mpr (Or.inl ⟨h1, hc⟩)⟩

lemma sum_symmDiff_SA_le (u v : Fin n) :
    ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤ I.d u v := by
  have h1 : ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤
      ∑ y ∈ symmDiff (I.T.anc u) (I.T.anc v), Cm.ws y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => ws_nonneg' Cm
      (MTSP811E.mem_symmDiff_ne_root hy))
    intro y hy
    simp only [Finset.mem_symmDiff, mem_SA] at hy ⊢
    tauto
  rw [← treeDist_wS] at h1
  exact h1.trans (Cm.hS.2 u v)

theorem surv_le_pfWeight (hP : ¬ Δ.Contracted pr P) {F : SimpleGraph (Fin n ⊕ Fin Co.m)}
    (hF : MTSPPME.IsPortRootedForest Δ.nodes Δ.cell P F) :
    ∑ x ∈ Δ.Surv pr P, Cm.ws x ≤ MTSPPME.pfWeight I.d Co.C Co.q F := by
  obtain ⟨-, hFE, hFR⟩ := hF

  have hcover : Δ.Surv pr P ⊆ F.edgeFinset.biUnion (Pth pr Δ P) := by
    intro y hy
    have hyP : Δ.cell y = P := ((mem_Surv Δ pr P).mp hy).2.2.2.2
    obtain ⟨p, ⟨-, ⟨W⟩⟩, -⟩ := hFR (.inl y) hyP
    have h1 : y ∈ pth pr Δ P (.inl y) :=
      (mem_SA Δ pr P).mpr ⟨mem_anc.mpr ⟨((mem_Surv Δ pr P).mp hy).1, isAnc_refl y⟩, hy⟩
    have h2 : y ∉ pth pr Δ P (.inr p) := Finset.notMem_empty y
    obtain ⟨α, β, hab, hy'⟩ := walk_cut pr Δ P y W h1 h2
    exact Finset.mem_biUnion.mpr ⟨s(α, β), mem_edgeFinset.mpr hab, hy'⟩

  have hPth : ∀ e, ∀ y ∈ Pth pr Δ P e, y ≠ I.T.root := by
    intro e
    induction e with
    | _ α β =>
      intro y hy
      have key : ∀ γ, y ∈ pth pr Δ P γ → y ≠ I.T.root := by
        intro γ hγ
        cases γ with
        | inl v => exact (mem_anc.mp (SA_sub_anc Δ pr P v hγ)).1
        | inr p => exact absurd hγ (Finset.notMem_empty y)
      rcases Finset.mem_symmDiff.mp hy with h | h
      · exact key α h.1
      · exact key β h.1

  have hedge : ∀ e ∈ F.edgeFinset, ∑ y ∈ Pth pr Δ P e, Cm.ws y ≤ MTSPPME.pfCost I.d Co.C Co.q e := by
    intro e he
    induction e with
    | _ α β =>
      have hab : F.Adj α β := mem_edgeFinset.mp he
      have hpre := hFE α β hab
      have port_bd : ∀ v p, Δ.cell v = P → MTSPGLE.IsPort Δ.nodes P p →
          ∑ y ∈ Δ.SA pr P v, Cm.ws y ≤ Co.C.dist (Co.q v) p := by
        intro v p hv hp
        by_cases h : Co.C.dist (Co.q v) p ≤ 6 * Co.r
        · have hg : Δ.GuardedReg pr v := ⟨by rw [hv]; exact hP, p, by rw [hv]; exact hp, h⟩
          rw [SA_eq_empty_of_guarded Δ pr P hg, Finset.sum_empty]
          exact MTSPPME.dist_nonneg Co.C _ _
        · have := sum_SA_le_r Δ pr P Cm v
          have hr := Co.hr
          push Not at h
          linarith
      cases α with
      | inl u =>
        cases β with
        | inl v =>
          show ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤
            min (I.d u v) (I.d v u)
          refine le_min (sum_symmDiff_SA_le Cm pr Δ P u v) ?_
          rw [symmDiff_comm]
          exact sum_symmDiff_SA_le Cm pr Δ P v u
        | inr p =>
          show ∑ y ∈ symmDiff (Δ.SA pr P u) ∅, Cm.ws y ≤ Co.C.dist (Co.q u) p
          rw [← Finset.bot_eq_empty, symmDiff_bot]
          exact port_bd u p hpre.1 hpre.2
      | inr p =>
        cases β with
        | inl v =>
          show ∑ y ∈ symmDiff ∅ (Δ.SA pr P v), Cm.ws y ≤ Co.C.dist (Co.q v) p
          rw [← Finset.bot_eq_empty, bot_symmDiff]
          exact port_bd v p hpre.1 hpre.2
        | inr p' => exact absurd hpre id
  calc ∑ x ∈ Δ.Surv pr P, Cm.ws x
      ≤ ∑ x ∈ F.edgeFinset.biUnion (Pth pr Δ P), Cm.ws x :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun y hy _ => by
          obtain ⟨e, -, hye⟩ := Finset.mem_biUnion.mp hy
          exact ws_nonneg' Cm (hPth e y hye))
    _ ≤ ∑ e ∈ F.edgeFinset, ∑ y ∈ Pth pr Δ P e, Cm.ws y :=
        sum_biUnion_le' _ _ _ (fun y hy => by
          obtain ⟨e, -, hye⟩ := Finset.mem_biUnion.mp hy
          exact ws_nonneg' Cm (hPth e y hye))
    _ ≤ ∑ e ∈ F.edgeFinset, MTSPPME.pfCost I.d Co.C Co.q e := Finset.sum_le_sum hedge
    _ = MTSPPME.pfWeight I.d Co.C Co.q F := rfl

lemma exists_prf {p₁ : Fin Co.m} (hp₁ : MTSPGLE.IsPort Δ.nodes P p₁) :
    ∃ F, MTSPPME.IsPortRootedForest Δ.nodes Δ.cell P F := by
  set GH : SimpleGraph (Fin n ⊕ Fin Co.m) :=
    fromEdgeSet {e | ∃ v, Δ.cell v = P ∧ e = s(Sum.inl v, Sum.inr p₁)} with hGH
  obtain ⟨F, hFle, hFac, hFr⟩ := GH.exists_isAcyclic_reachable_eq_le
  have hFr' : ∀ x y, F.Reachable x y ↔ GH.Reachable x y := fun x y => by rw [hFr]
  let φ : Fin n ⊕ Fin Co.m → Fin Co.m := fun z => match z with
    | .inl _ => p₁
    | .inr p => p
  have hφadj : ∀ x y, GH.Adj x y → φ x = φ y := by
    intro x y hxy
    rw [hGH, fromEdgeSet_adj] at hxy
    obtain ⟨⟨v, -, he⟩, -⟩ := hxy
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hφreach : ∀ x y, GH.Reachable x y → φ x = φ y := by
    intro x y ⟨W⟩
    induction W with
    | nil => rfl
    | cons h _ ih => exact (hφadj _ _ h).trans ih
  refine ⟨F, hFac, ?_, ?_⟩
  · intro x y hxy
    have hxy' := hFle hxy
    rw [hGH, fromEdgeSet_adj] at hxy'
    obtain ⟨⟨v, hv, he⟩, -⟩ := hxy'
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv, hp₁⟩
    · exact ⟨hv, hp₁⟩
  · intro z hz
    refine ⟨φ z, ?_, fun p hp => (hφreach _ _ ((hFr' _ _).mp hp.2)).symm⟩
    cases z with
    | inr p => exact ⟨hz, Reachable.refl _⟩
    | inl v =>
      refine ⟨hp₁, (hFr' _ _).mpr (Adj.reachable ?_)⟩
      rw [hGH, fromEdgeSet_adj]
      exact ⟨⟨v, hz, rfl⟩, Sum.inl_ne_inr⟩

theorem claim_8_6_pf (hP : ¬ Δ.Contracted pr P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P := by
  rw [RP_sub_GP_eq Δ pr P Cm]
  obtain ⟨p₁, -, -, -, hp₁, -⟩ := Δ.interval_of_not_buffer P (fun hb => hP (Or.inl hb))
  obtain ⟨F₀, hF₀⟩ := exists_prf Δ P hp₁
  have : Nonempty {F : SimpleGraph (Fin n ⊕ Fin Co.m) // MTSPPME.IsPortRootedForest Δ.nodes Δ.cell P F} :=
    ⟨⟨F₀, hF₀⟩⟩
  unfold CellDec.mPc MTSPPME.mP
  exact le_ciInf fun F => surv_le_pfWeight Cm pr Δ P hP F.2

end C86

end MTSPS8E

end ASM59


section ASM60
-- from Solutions.S8.E_L88

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

namespace E88

noncomputable def key (I : Inst n) (y : Fin n) : ℕ := y.val + (I.T.anc y).card * n

lemma anc_eq_insert {y : Fin n} (hy : y ≠ I.T.root) :
    I.T.anc y = insert y (I.T.anc (I.T.par y)) := by
  ext x
  rw [Finset.mem_insert, mem_anc, mem_anc]
  constructor
  · rintro ⟨hx, h⟩
    rcases isAnc_cases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨hy, isAnc_refl _⟩
    · exact ⟨hx, isAnc_of_par h⟩

lemma not_mem_anc_par {y : Fin n} (hy : y ≠ I.T.root) : y ∉ I.T.anc (I.T.par y) := by
  rw [mem_anc]; rintro ⟨-, h⟩; exact hy (eq_root_of_isAnc_par h)

lemma card_anc_par {y : Fin n} (hy : y ≠ I.T.root) :
    (I.T.anc y).card = (I.T.anc (I.T.par y)).card + 1 := by
  rw [anc_eq_insert hy, Finset.card_insert_of_notMem (not_mem_anc_par hy)]

lemma key_par_lt {y : Fin n} (hy : y ≠ I.T.root) : key I (I.T.par y) < key I y := by
  unfold key
  rw [card_anc_par hy, Nat.succ_mul]
  have := (I.T.par y).isLt
  omega

lemma key_inj {y z : Fin n} (h : key I y = key I z) : y = z := by
  have h1 : key I y % n = y.val := by
    unfold key; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  have h2 : key I z % n = z.val := by
    unfold key; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
  exact Fin.ext (by rw [← h1, ← h2, h])

section Defs
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

noncomputable def rk (y : Fin n) : ℕ := ((Δ.Surv pr P).filter (fun z => key I z < key I y)).card

noncomputable def kS : ℕ := (Δ.Surv pr P).card

noncomputable def LL (Co : Core I) (p₁ p₂ : Fin Co.m) : ℕ := (Co.C.path p₁ p₂).length

noncomputable def NN : ℕ := LL Co p₁ p₂ + kS pr Δ P

noncomputable def nd (y : Fin n) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  ⟨min (LL Co p₁ p₂ + 1 + rk pr Δ P y) (NN pr Δ P p₁ p₂), Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def sn (i : ℕ) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  ⟨min i (NN pr Δ P p₁ p₂), Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def sig (x : Fin n) : ℕ :=
  if h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = MTSPGLE.proj Co.C Δ.nodes P (Co.q x)
  then h.choose else 0

noncomputable def posA (Co : Core I) (p₁ p₂ : Fin Co.m) (v : Fin n) : ℕ :=
  if h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = Co.q v then h.choose else 0

noncomputable def dec (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Fin n :=
  if h : ∃ y ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y = z then h.choose else I.T.root

noncomputable def parA (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  if z.val = 0 then 0
  else if h : z.val ≤ LL Co p₁ p₂ then ⟨z.val - 1, by omega⟩
  else if I.T.par (dec pr Δ P p₁ p₂ z) ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ (I.T.par (dec pr Δ P p₁ p₂ z))
  else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att (dec pr Δ P p₁ p₂ z)))

noncomputable def hwA (z : Fin (NN pr Δ P p₁ p₂ + 1)) : ℝ :=
  if LL Co p₁ p₂ < z.val then Cm.ws (dec pr Δ P p₁ p₂ z) else 0

noncomputable def evA (v : Fin n) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  if v ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ v else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att v))

end Defs

section Index
variable (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma Surv_ne_root {y : Fin n} (hy : y ∈ Δ.Surv pr P) : y ≠ I.T.root :=
  ((mem_Surv Δ pr P).mp hy).1

lemma rk_lt_of_key {y y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) (h : key I y' < key I y) :
    rk pr Δ P y' < rk pr Δ P y := by
  unfold rk
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨y', ?_, ?_⟩)
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · exact Finset.mem_filter.mpr ⟨hy', h⟩
  · rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2

lemma rk_lt_kS {y : Fin n} (hy : y ∈ Δ.Surv pr P) : rk pr Δ P y < kS pr Δ P := by
  unfold rk kS
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨y, hy, ?_⟩)
  rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2

lemma rk_inj {y z : Fin n} (hy : y ∈ Δ.Surv pr P) (hz : z ∈ Δ.Surv pr P)
    (h : rk pr Δ P y = rk pr Δ P z) : y = z := by
  rcases lt_trichotomy (key I y) (key I z) with h' | h' | h'
  · exact absurd h (rk_lt_of_key pr Δ P hy h').ne
  · exact key_inj h'
  · exact absurd h.symm (rk_lt_of_key pr Δ P hz h').ne

lemma NN_eq : NN pr Δ P p₁ p₂ = LL Co p₁ p₂ + kS pr Δ P := rfl

lemma nd_val {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    (nd pr Δ P p₁ p₂ y).val = LL Co p₁ p₂ + 1 + rk pr Δ P y := by
  have := rk_lt_kS pr Δ P hy
  have := NN_eq pr Δ P p₁ p₂
  show min (LL Co p₁ p₂ + 1 + rk pr Δ P y) (NN pr Δ P p₁ p₂) = _
  omega

lemma nd_inj {y z : Fin n} (hy : y ∈ Δ.Surv pr P) (hz : z ∈ Δ.Surv pr P)
    (h : nd pr Δ P p₁ p₂ y = nd pr Δ P p₁ p₂ z) : y = z := by
  have h' := congrArg Fin.val h
  rw [nd_val pr Δ P p₁ p₂ hy, nd_val pr Δ P p₁ p₂ hz] at h'
  exact rk_inj pr Δ P hy hz (by omega)

lemma sn_val {i : ℕ} (hi : i ≤ LL Co p₁ p₂) : (sn pr Δ P p₁ p₂ i).val = i := by
  have := NN_eq pr Δ P p₁ p₂
  show min i (NN pr Δ P p₁ p₂) = i
  omega

lemma sn_le (i : ℕ) : (sn pr Δ P p₁ p₂ i).val ≤ i := by
  show min i (NN pr Δ P p₁ p₂) ≤ i
  omega

lemma sig_spec (hne : (Δ.nodes P).Nonempty)
    (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (x : Fin n) :
    sig Δ P p₁ p₂ x ≤ LL Co p₁ p₂ ∧
      (Co.C.path p₁ p₂).getVert (sig Δ P p₁ p₂ x) = MTSPGLE.proj Co.C Δ.nodes P (Co.q x) := by
  have hm := MTSPGLE.proj_mem Co.C Δ.nodes hne (Co.q x)
  rw [hI, List.mem_toFinset] at hm
  have h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = MTSPGLE.proj Co.C Δ.nodes P (Co.q x) :=
    MTSPRCE.exists_pos Co.C p₁ p₂ hm
  unfold sig; rw [dif_pos h]; exact h.choose_spec

lemma sig_le (x : Fin n) : sig Δ P p₁ p₂ x ≤ LL Co p₁ p₂ := by
  unfold sig; split_ifs with h
  · exact h.choose_spec.1
  · exact Nat.zero_le _

lemma posA_spec (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) {v : Fin n}
    (hv : Δ.cell v = P) :
    posA Co p₁ p₂ v ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert (posA Co p₁ p₂ v) = Co.q v := by
  have hm : Co.q v ∈ (Co.C.path p₁ p₂).support := by
    have := Δ.hcell' v; rw [hv, hI, List.mem_toFinset] at this; exact this
  have h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = Co.q v :=
    MTSPRCE.exists_pos Co.C p₁ p₂ hm
  unfold posA; rw [dif_pos h]; exact h.choose_spec

lemma exists_nd {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : LL Co p₁ p₂ < z.val) :
    ∃ y ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y = z := by
  have himg : (Δ.Surv pr P).image (rk pr Δ P) = Finset.range (kS pr Δ P) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (rk_lt_kS pr Δ P hy)
    · rw [Finset.card_range, Finset.card_image_of_injOn (fun y hy z hz h => rk_inj pr Δ P hy hz h)]
      rfl
  have hzl := z.isLt
  have := NN_eq pr Δ P p₁ p₂
  have : z.val - LL Co p₁ p₂ - 1 ∈ Finset.range (kS pr Δ P) := Finset.mem_range.mpr (by omega)
  rw [← himg] at this
  obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp this
  refine ⟨y, hy, Fin.ext ?_⟩
  rw [nd_val pr Δ P p₁ p₂ hy]
  omega

lemma dec_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) : dec pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) = y := by
  have h : ∃ y' ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y' = nd pr Δ P p₁ p₂ y := ⟨y, hy, rfl⟩
  unfold dec; rw [dif_pos h]
  exact nd_inj pr Δ P p₁ p₂ h.choose_spec.1 hy h.choose_spec.2

lemma dec_spec {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : LL Co p₁ p₂ < z.val) :
    dec pr Δ P p₁ p₂ z ∈ Δ.Surv pr P ∧ nd pr Δ P p₁ p₂ (dec pr Δ P p₁ p₂ z) = z := by
  obtain ⟨y, hy, rfl⟩ := exists_nd pr Δ P p₁ p₂ hz
  rw [dec_nd pr Δ P p₁ p₂ hy]; exact ⟨hy, rfl⟩

lemma nd_gt {y : Fin n} (hy : y ∈ Δ.Surv pr P) : LL Co p₁ p₂ < (nd pr Δ P p₁ p₂ y).val := by
  rw [nd_val pr Δ P p₁ p₂ hy]; omega

lemma nd_lt_nd {y y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) (hy : y ∈ Δ.Surv pr P)
    (h : key I y' < key I y) : nd pr Δ P p₁ p₂ y' < nd pr Δ P p₁ p₂ y := by
  rw [Fin.lt_def, nd_val pr Δ P p₁ p₂ hy, nd_val pr Δ P p₁ p₂ hy']
  have := rk_lt_of_key pr Δ P hy' h
  omega

lemma parA_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    parA pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) =
      if I.T.par y ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ (I.T.par y)
      else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y)) := by
  have h := nd_gt pr Δ P p₁ p₂ hy
  unfold parA
  rw [if_neg (by omega), dif_neg (by omega), dec_nd pr Δ P p₁ p₂ hy]

lemma hparA : ∀ x, x ≠ 0 → parA pr Δ P p₁ p₂ x < x := by
  intro x hx
  have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
  by_cases hL : x.val ≤ LL Co p₁ p₂
  · unfold parA
    rw [if_neg hx0, dif_pos hL, Fin.lt_def]
    simp only
    omega
  · push Not at hL
    obtain ⟨hy, hnd⟩ := dec_spec pr Δ P p₁ p₂ hL
    set y := dec pr Δ P p₁ p₂ x
    rw [← hnd, parA_nd pr Δ P p₁ p₂ hy]
    split_ifs with hp
    · exact nd_lt_nd pr Δ P p₁ p₂ hp hy (key_par_lt (Surv_ne_root pr Δ P hy))
    · rw [Fin.lt_def]
      have := sn_le pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y))
      have := sig_le Δ P p₁ p₂ (Co.att y)
      have := nd_gt pr Δ P p₁ p₂ hy
      omega

lemma hspineA : ∀ z : Fin (NN pr Δ P p₁ p₂ + 1), z ≠ 0 → z.val ≤ LL Co p₁ p₂ →
    (parA pr Δ P p₁ p₂ z).val + 1 = z.val := by
  intro z hz hL
  have hz0 : z.val ≠ 0 := fun h => hz (Fin.ext h)
  unfold parA
  rw [if_neg hz0, dif_pos hL]
  simp only
  omega

end Index

lemma att_par {y : Fin n} (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) :
    Co.att y = Co.att (I.T.par y) := by
  unfold Core.att
  set r := I.T.att Co.hullV (I.T.par y)
  have hr : I.T.IsAnc r y := isAnc_of_par (att_isAnc _ _)
  have hyr : y ≠ r := by
    intro e
    rcases att_mem (T := I.T) Co.hullV (I.T.par y) with h | h
    · exact hyH (e ▸ h)
    · exact hy (e.trans h)
  refine att_unique hr (att_mem _ _) ?_
  intro z hz
  rw [mem_up] at hz
  rcases isAnc_cases hz.2.1 with rfl | h
  · exact hyH
  · exact not_mem_of_mem_up_att (mem_up.mpr ⟨hz.1, h, hz.2.2⟩)

section Tree
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma SA_insert {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    Δ.SA pr P y = insert y (Δ.SA pr P (I.T.par y)) := by
  ext z
  rw [Finset.mem_insert, mem_SA, mem_SA, anc_eq_insert (Surv_ne_root pr Δ P hy), Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, hz⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h, hz⟩
  · rintro (rfl | ⟨h, hz⟩)
    · exact ⟨Or.inl rfl, hy⟩
    · exact ⟨Or.inr h, hz⟩

lemma SA_par_empty {y : Fin n} (hy : y ∈ Δ.Surv pr P) (hp : I.T.par y ∉ Δ.Surv pr P) :
    Δ.SA pr P (I.T.par y) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  rw [mem_SA, mem_anc] at hz
  exact hp (Surv_convex Δ pr P hy hz.2 (isAnc_par y) hz.1.2)

lemma SA_sub_Surv (v : Fin n) : Δ.SA pr P v ⊆ Δ.Surv pr P := fun _ h => ((mem_SA Δ pr P).mp h).2

lemma hang_step {x : Fin (NN pr Δ P p₁ p₂ + 1)} (hx0 : x ≠ 0) (hL : LL Co p₁ p₂ < x.val) :
    MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) x =
      insert x (MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂)
        (parA pr Δ P p₁ p₂ x)) := by
  unfold MTSPRCE.hang
  rw [MTSPCC.anc_of_ne _ _ hx0, List.toFinset_cons, Finset.filter_insert, if_pos hL]

lemma nd_ne_zero {y : Fin n} (hy : y ∈ Δ.Surv pr P) : nd pr Δ P p₁ p₂ y ≠ 0 := by
  intro h
  have := nd_gt pr Δ P p₁ p₂ hy
  rw [h, Fin.val_zero] at this
  omega

lemma sn_le_L (i : ℕ) (hi : i ≤ LL Co p₁ p₂) : (sn pr Δ P p₁ p₂ i).val ≤ LL Co p₁ p₂ :=
  (sn_le pr Δ P p₁ p₂ i).trans hi

lemma foot_nd_aux : ∀ k, ∀ y, y ∈ Δ.Surv pr P → (I.T.anc y).card = k →
    MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (nd pr Δ P p₁ p₂ y) =
      sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y)) ∧
    MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (nd pr Δ P p₁ p₂ y) =
      (Δ.SA pr P y).image (nd pr Δ P p₁ p₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy hk
    have hyr := Surv_ne_root pr Δ P hy
    have hyH : y ∉ Co.hullV := ((mem_Surv Δ pr P).mp hy).2.1.2
    have hgt := nd_gt pr Δ P p₁ p₂ hy
    rw [MTSPRCE.foot_of_lt _ _ _ hgt, hang_step pr Δ P p₁ p₂ (nd_ne_zero pr Δ P p₁ p₂ hy) hgt,
      parA_nd pr Δ P p₁ p₂ hy, SA_insert pr Δ P hy, Finset.image_insert]
    by_cases hp : I.T.par y ∈ Δ.Surv pr P
    · rw [if_pos hp]
      obtain ⟨h1, h2⟩ := ih _ (by rw [← hk, card_anc_par hyr]; omega) (I.T.par y) hp rfl
      rw [h1, h2, ← att_par hyr hyH]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hp, SA_par_empty pr Δ P hy hp, Finset.image_empty,
        MTSPRCE.hang_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _)),
        MTSPRCE.foot_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _))]
      exact ⟨rfl, rfl⟩

lemma foot_ev (v : Fin n) :
    MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v) =
      sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att v)) := by
  unfold evA
  split_ifs with h
  · exact (foot_nd_aux pr Δ P p₁ p₂ _ v h rfl).1
  · exact MTSPRCE.foot_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _))

lemma hang_ev {v : Fin n} (hv : Δ.cell v = P) :
    MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v) =
      (Δ.SA pr P v).image (nd pr Δ P p₁ p₂) := by
  unfold evA
  split_ifs with h
  · exact (foot_nd_aux pr Δ P p₁ p₂ _ v h rfl).2
  · rw [MTSPRCE.hang_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _)),
      SA_eq_empty_of_not_mem Δ pr P hv h, Finset.image_empty]

lemma hw_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    hwA Cm pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) = Cm.ws y := by
  unfold hwA; rw [if_pos (nd_gt pr Δ P p₁ p₂ hy), dec_nd pr Δ P p₁ p₂ hy]

lemma sum_image_nd {A : Finset (Fin n)} (hA : A ⊆ Δ.Surv pr P) :
    ∑ z ∈ A.image (nd pr Δ P p₁ p₂), hwA Cm pr Δ P p₁ p₂ z = ∑ y ∈ A, Cm.ws y := by
  rw [Finset.sum_image (fun y hy z hz h => nd_inj pr Δ P p₁ p₂ (hA hy) (hA hz) h)]
  exact Finset.sum_congr rfl fun y hy => hw_nd Cm pr Δ P p₁ p₂ (hA hy)

lemma symmDiff_image_nd {A B : Finset (Fin n)} (hA : A ⊆ Δ.Surv pr P) (hB : B ⊆ Δ.Surv pr P) :
    symmDiff (A.image (nd pr Δ P p₁ p₂)) (B.image (nd pr Δ P p₁ p₂)) =
      (symmDiff A B).image (nd pr Δ P p₁ p₂) := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_image]
  constructor
  · rintro (⟨⟨y, hyA, rfl⟩, hn⟩ | ⟨⟨y, hyB, rfl⟩, hn⟩)
    · exact ⟨y, Or.inl ⟨hyA, fun hyB => hn ⟨y, hyB, rfl⟩⟩, rfl⟩
    · exact ⟨y, Or.inr ⟨hyB, fun hyA => hn ⟨y, hyA, rfl⟩⟩, rfl⟩
  · rintro ⟨y, (⟨hyA, hyB⟩ | ⟨hyB, hyA⟩), rfl⟩
    · refine Or.inl ⟨⟨y, hyA, rfl⟩, ?_⟩
      rintro ⟨y', hy'B, he⟩
      exact hyB (nd_inj pr Δ P p₁ p₂ (hB hy'B) (hA hyA) he ▸ hy'B)
    · refine Or.inr ⟨⟨y, hyB, rfl⟩, ?_⟩
      rintro ⟨y', hy'A, he⟩
      exact hyA (nd_inj pr Δ P p₁ p₂ (hA hy'A) (hB hyB) he ▸ hy'A)

lemma sum_hang_ev {u v : Fin n} (hu : Δ.cell u = P) (hv : Δ.cell v = P) :
    ∑ z ∈ symmDiff
        (MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ u))
        (MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v)),
        hwA Cm pr Δ P p₁ p₂ z =
      ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y := by
  rw [hang_ev pr Δ P p₁ p₂ hu, hang_ev pr Δ P p₁ p₂ hv,
    symmDiff_image_nd pr Δ P p₁ p₂ (SA_sub_Surv pr Δ P u) (SA_sub_Surv pr Δ P v)]
  refine sum_image_nd Cm pr Δ P p₁ p₂ (fun y hy => ?_)
  rcases Finset.mem_symmDiff.mp hy with h | h
  · exact SA_sub_Surv pr Δ P u h.1
  · exact SA_sub_Surv pr Δ P v h.1

lemma depth_ev {v : Fin n} (hv : Δ.cell v = P) :
    MTSPRCE.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (hwA Cm pr Δ P p₁ p₂)
      (evA pr Δ P p₁ p₂ v) = ∑ y ∈ Δ.SA pr P v, Cm.ws y := by
  unfold MTSPRCE.depth
  rw [hang_ev pr Δ P p₁ p₂ hv]
  exact sum_image_nd Cm pr Δ P p₁ p₂ (SA_sub_Surv pr Δ P v)

lemma sum_hanging :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (NN pr Δ P p₁ p₂ + 1) => LL Co p₁ p₂ < z.val),
      hwA Cm pr Δ P p₁ p₂ z = ∑ y ∈ Δ.Surv pr P, Cm.ws y := by
  have : Finset.univ.filter (fun z : Fin (NN pr Δ P p₁ p₂ + 1) => LL Co p₁ p₂ < z.val) =
      (Δ.Surv pr P).image (nd pr Δ P p₁ p₂) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact exists_nd pr Δ P p₁ p₂ h
    · rintro ⟨y, hy, rfl⟩; exact nd_gt pr Δ P p₁ p₂ hy
  rw [this]
  exact sum_image_nd Cm pr Δ P p₁ p₂ (subset_refl _)

lemma hw_nonneg (z : Fin (NN pr Δ P p₁ p₂ + 1)) : 0 ≤ hwA Cm pr Δ P p₁ p₂ z := by
  unfold hwA
  split_ifs with h
  · exact ws_nonneg' Cm (Surv_ne_root pr Δ P (dec_spec pr Δ P p₁ p₂ h).1)
  · exact le_refl 0

end Tree

noncomputable def Cb (Cm : Cmp I Co) : WeightedTree (Fin Co.m) :=
  MTSPAL.reweight Co.C Cm.Cs.w (fun e he => Cm.Cs.w_nonneg e (by rw [Cm.hCsG]; exact he))

section Spine
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma Cs_dist_eq (x y : Fin Co.m) : Cm.Cs.dist x y = (Cb Cm).dist x y := by
  rw [MTSPAL.dist_eq_Pk, MTSPAL.dist_eq_Pk]
  have : MTSPAL.Pk Cm.Cs x y = MTSPAL.Pk (Cb Cm) x y := by
    ext f
    rw [MTSPAL.mem_Pk, MTSPAL.mem_Pk]
    show f ∈ Cm.Cs.G.edgeSet ∧ ¬ (Cm.Cs.G.deleteEdges {f}).Reachable x y ↔
      f ∈ Co.C.G.edgeSet ∧ ¬ (Co.C.G.deleteEdges {f}).Reachable x y
    rw [Cm.hCsG]
  rw [this]; rfl

lemma Cb_dist_proj (hne : (Δ.nodes P).Nonempty) (x y : Fin Co.m) :
    (Cb Cm).dist (MTSPGLE.proj Co.C Δ.nodes P x) (MTSPGLE.proj Co.C Δ.nodes P y) ≤ (Cb Cm).dist x y := by
  rw [MTSPAL.dist_eq_Pk, MTSPAL.dist_eq_Pk]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f hf _ =>
    (Cb Cm).w_nonneg f (mem_edgeFinset.mp (MTSPAL.Pk_subset _ _ _ hf)))
  intro f hf
  rw [MTSPAL.mem_Pk] at hf ⊢
  refine ⟨hf.1, ?_⟩
  have h1 : f ∈ (Co.C.path (MTSPGLE.proj Co.C Δ.nodes P x) (MTSPGLE.proj Co.C Δ.nodes P y)).edges :=
    (MTSPAL.WT.mem_path_edges Co.C _ _ f).mpr hf.2
  exact (MTSPAL.WT.mem_path_edges Co.C x y f).mp
    (MTSPGLE.path_proj Co.C Δ.nodes Δ.hconn' hne x y h1).2

lemma hN : (Co.C.path p₁ p₂).length ≤ NN pr Δ P p₁ p₂ := Nat.le_add_right _ _

lemma Cb_dist_spine {i : ℕ} (hi : i ≤ LL Co p₁ p₂) :
    (Cb Cm).dist ((Co.C.path p₁ p₂).getVert i) p₁ =
      MTSPRCE.ps (MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) i :=
  (MTSPRCE.interval_dists (Cb Cm) p₁ p₂ (hN pr Δ P p₁ p₂)).1 i hi

lemma abs_ps_le {i j : ℕ} (hi : i ≤ LL Co p₁ p₂) (hj : j ≤ LL Co p₁ p₂) :
    |MTSPRCE.ps (MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) i -
      MTSPRCE.ps (MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) j| ≤
      (Cb Cm).dist ((Co.C.path p₁ p₂).getVert i) ((Co.C.path p₁ p₂).getVert j) := by
  rw [← Cb_dist_spine Cm pr Δ P p₁ p₂ hi, ← Cb_dist_spine Cm pr Δ P p₁ p₂ hj]
  have t1 := wt_dist_triangle (Cb Cm) ((Co.C.path p₁ p₂).getVert i) ((Co.C.path p₁ p₂).getVert j) p₁
  have t2 := wt_dist_triangle (Cb Cm) ((Co.C.path p₁ p₂).getVert j) ((Co.C.path p₁ p₂).getVert i) p₁
  have hc := MTSPAL.WT.dist_comm (Cb Cm) ((Co.C.path p₁ p₂).getVert j) ((Co.C.path p₁ p₂).getVert i)
  rw [abs_le]; constructor <;> linarith

lemma pathA_eq (K : WeightedTree (Fin Co.m)) (N : ℕ) (z : Fin (N + 1)) (h0 : 0 < z.val)
    (hz : z.val ≤ (K.path p₁ p₂).length) :
    MTSPRCE.pathA K p₁ p₂ N z = K.w s((K.path p₁ p₂).getVert (z.val - 1), (K.path p₁ p₂).getVert z.val) := by
  unfold MTSPRCE.pathA
  rw [dif_pos ⟨h0, by rw [MTSPRCE.length_pathW]; exact hz⟩]
  simp only [MTSPRCE.pathW, List.getElem_map]
  rw [Walk.darts_getElem_eq_getVert]
  simp only
  congr 3
  omega

lemma pathA_out (K : WeightedTree (Fin Co.m)) (N : ℕ) (z : Fin (N + 1))
    (h : ¬ (0 < z.val ∧ z.val ≤ (K.path p₁ p₂).length)) : MTSPRCE.pathA K p₁ p₂ N z = 0 := by
  unfold MTSPRCE.pathA
  rw [dif_neg (by rw [MTSPRCE.length_pathW]; exact h)]

lemma hba (z : Fin (NN pr Δ P p₁ p₂ + 1)) :
    MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z ≤ MTSPRCE.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂) z := by
  by_cases h : 0 < z.val ∧ z.val ≤ (Co.C.path p₁ p₂).length
  · rw [pathA_eq p₁ p₂ (Cb Cm) _ z h.1 h.2, pathA_eq p₁ p₂ Co.C _ z h.1 h.2]
    have hadj : Co.C.G.Adj ((Co.C.path p₁ p₂).getVert (z.val - 1)) ((Co.C.path p₁ p₂).getVert z.val) := by
      have := (Co.C.path p₁ p₂).adj_getVert_succ (i := z.val - 1) (by omega)
      rwa [show z.val - 1 + 1 = z.val by omega] at this
    exact Cm.hCsle _ hadj
  · rw [pathA_out p₁ p₂ (Cb Cm) _ z h, pathA_out p₁ p₂ Co.C _ z h]

noncomputable def eW (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Sym2 (Fin Co.m) :=
  s((Co.C.path p₁ p₂).getVert (z.val - 1), (Co.C.path p₁ p₂).getVert z.val)

lemma b_eq {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : z ∈ MTSPRCE.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z = Cm.Cs.w (eW pr Δ P p₁ p₂ z) := by
  rw [MTSPRCE.mem_sp] at hz
  exact pathA_eq p₁ p₂ (Cb Cm) _ z hz.1 hz.2

lemma inside_mem_edges (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) {x y : Fin Co.m}
    (hg : Co.C.G.Adj x y) (hin : MTSPGLE.Inside Δ.nodes P s(x, y)) :
    s(x, y) ∈ (Co.C.path p₁ p₂).edges := by
  have hx := hin x (Sym2.mem_mk_left x y)
  have hy := hin y (Sym2.mem_mk_right x y)
  rw [hI, List.mem_toFinset] at hx hy
  by_contra hne
  have reach : ∀ z ∈ (Co.C.path p₁ p₂).support, (Co.C.G.deleteEdges {s(x, y)}).Reachable p₁ z := by
    intro z hz
    exact ⟨((Co.C.path p₁ p₂).takeUntil z hz).toDeleteEdge s(x, y)
      (fun h => hne ((Co.C.path p₁ p₂).edges_takeUntil_subset_edges hz h))⟩
  exact MTSPGLE.not_reach_of_adj Co.C.isTree.isAcyclic hg ((reach x hx).symm.trans (reach y hy))

lemma mem_edges_getVert {f : Sym2 (Fin Co.m)} (hf : f ∈ (Co.C.path p₁ p₂).edges) :
    ∃ i, i < LL Co p₁ p₂ ∧ f = s((Co.C.path p₁ p₂).getVert i, (Co.C.path p₁ p₂).getVert (i + 1)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨i, by rw [Walk.length_edges] at hi; exact hi, ?_⟩
  exact Walk.getElem_edges hi

lemma guardSeg_sub₁ (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (g : ℕ)
    (hg : ∀ i, i ≤ LL Co p₁ p₂ → MTSPRCE.ps (MTSPRCE.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) i ≤ 6 * Co.r →
      i ≤ g) :
    Δ.guardSeg P p₁ ⊆ (MTSPRCE.sp (NN pr Δ P p₁ p₂) (min g (LL Co p₁ p₂))).image (eW pr Δ P p₁ p₂) := by
  intro f hf
  unfold CellDec.guardSeg at hf
  rw [Finset.mem_filter, mem_edgeFinset] at hf
  obtain ⟨hfE, hin, hd⟩ := hf
  induction f with
  | _ x y =>
    obtain ⟨i, hi, he⟩ := mem_edges_getVert p₁ p₂ (inside_mem_edges Δ P p₁ p₂ hI hfE hin)
    have hd' := hd ((Co.C.path p₁ p₂).getVert (i + 1)) (by rw [he]; exact Sym2.mem_mk_right _ _)
    rw [(MTSPRCE.interval_dists Co.C p₁ p₂ (hN pr Δ P p₁ p₂)).1 (i + 1) hi] at hd'
    have hig := hg (i + 1) hi hd'
    refine Finset.mem_image.mpr ⟨⟨i + 1, by have := hN pr Δ P p₁ p₂; unfold LL at hi; omega⟩, ?_, ?_⟩
    · rw [MTSPRCE.mem_sp]; simp only; omega
    · rw [he]; unfold eW; simp only [Nat.add_sub_cancel]

lemma guardSeg_sub₂ (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (g : ℕ)
    (hg : ∀ i, i ≤ LL Co p₁ p₂ →
      MTSPRCE.ps (MTSPRCE.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) (LL Co p₁ p₂) -
        MTSPRCE.ps (MTSPRCE.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) i ≤ 6 * Co.r → g ≤ i) :
    Δ.guardSeg P p₂ ⊆ (MTSPRCE.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂) \ MTSPRCE.sp (NN pr Δ P p₁ p₂) g).image
      (eW pr Δ P p₁ p₂) := by
  intro f hf
  unfold CellDec.guardSeg at hf
  rw [Finset.mem_filter, mem_edgeFinset] at hf
  obtain ⟨hfE, hin, hd⟩ := hf
  induction f with
  | _ x y =>
    obtain ⟨i, hi, he⟩ := mem_edges_getVert p₁ p₂ (inside_mem_edges Δ P p₁ p₂ hI hfE hin)
    have hd' := hd ((Co.C.path p₁ p₂).getVert i) (by rw [he]; exact Sym2.mem_mk_left _ _)
    rw [(MTSPRCE.interval_dists Co.C p₁ p₂ (hN pr Δ P p₁ p₂)).2.1 i hi.le] at hd'
    have hig := hg i hi.le hd'
    refine Finset.mem_image.mpr ⟨⟨i + 1, by have := hN pr Δ P p₁ p₂; unfold LL at hi; omega⟩, ?_, ?_⟩
    · rw [Finset.mem_sdiff, MTSPRCE.mem_sp, MTSPRCE.mem_sp]; simp only; omega
    · rw [he]; unfold eW; simp only [Nat.add_sub_cancel]

lemma eW_nonneg {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : z ∈ MTSPRCE.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    0 ≤ Cm.Cs.w (eW pr Δ P p₁ p₂ z) := by
  have hz' := MTSPRCE.mem_sp.mp hz
  have hadj : Co.C.G.Adj ((Co.C.path p₁ p₂).getVert (z.val - 1)) ((Co.C.path p₁ p₂).getVert z.val) := by
    have := (Co.C.path p₁ p₂).adj_getVert_succ (i := z.val - 1) (by unfold LL at hz'; omega)
    rwa [show z.val - 1 + 1 = z.val by omega] at this
  exact Cm.Cs.w_nonneg _ (by rw [Cm.hCsG]; exact hadj)

lemma sum_image_eW_le (A : Finset (Fin (NN pr Δ P p₁ p₂ + 1))) (hA : A ⊆ MTSPRCE.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    ∑ f ∈ A.image (eW pr Δ P p₁ p₂), Cm.Cs.w f ≤
      ∑ z ∈ A, MTSPRCE.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z := by
  refine (Finset.sum_image_le_of_nonneg (fun f hf => ?_)).trans (le_of_eq ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
    exact eW_nonneg Cm pr Δ P p₁ p₂ (hA hz)
  · exact Finset.sum_congr rfl fun z hz => (b_eq Cm pr Δ P p₁ p₂ (hA hz)).symm

end Spine

section Dom
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)

lemma treeDist_att (v : Fin n) : treeDist I.E Cm.wS (Co.att v) v = ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y := by
  rw [treeDist_wS, symmDiff_comm]
  unfold Core.att
  rw [MTSP811E.symmDiff_anc_eq_up (att_isAnc _ _)]

lemma key_ineq (u v : Fin n) :
    ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y + treeDist I.E Cm.wS (Co.att u) (Co.att v) ≤
      treeDist I.E Cm.wS u v := by
  have hdisj : Disjoint (symmDiff (Δ.SA pr P u) (Δ.SA pr P v))
      (symmDiff (I.T.anc (Co.att u)) (I.T.anc (Co.att v))) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hS : y ∈ Δ.Surv pr P := by
      rcases Finset.mem_symmDiff.mp hy with h | h
      · exact SA_sub_Surv pr Δ P u h.1
      · exact SA_sub_Surv pr Δ P v h.1
    have hH : y ∈ Co.hullV := by
      rcases Finset.mem_symmDiff.mp hy' with h | h
      · exact anc_att_hullV h.1
      · exact anc_att_hullV h.1
    exact ((mem_Surv Δ pr P).mp hS).2.1.2 hH
  rw [treeDist_wS, treeDist_wS, ← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun y hy _ => ws_nonneg' Cm (MTSP811E.mem_symmDiff_ne_root hy))
  intro y hy
  rcases Finset.mem_union.mp hy with h | h
  · simp only [Finset.mem_symmDiff, mem_SA] at h ⊢
    tauto
  · have side : ∀ a b : Fin n, y ∈ I.T.anc (Co.att a) → y ∉ I.T.anc (Co.att b) →
        y ∈ I.T.anc a ∧ y ∉ I.T.anc b := by
      intro a b ha hb
      refine ⟨anc_mono (att_isAnc _ _) ha, fun hb' => hb ?_⟩
      have hyH := anc_att_hullV ha
      by_contra hn
      exact not_mem_of_mem_up_att (T := I.T) (mem_up.mpr ⟨(mem_anc.mp hb').1, (mem_anc.mp hb').2,
        fun h => hn (mem_anc.mpr ⟨(mem_anc.mp hb').1, h⟩)⟩) hyH
    rcases Finset.mem_symmDiff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_symmDiff.mpr (Or.inl (side u v h1 h2))
    · exact Finset.mem_symmDiff.mpr (Or.inr (side v u h1 h2))

end Dom

end E88

open E88 in

theorem lemma_8_8_model_pf (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)
    (hP : ¬ Δ.Contracted pr P) (hund : ¬ Δ.Damaged pr Cm P) (_hok : ∃ δ, ParOK Co pr δ) (KP : ℝ)
    (hKP : Δ.IsKPBound P KP) :
    Δ.wP P - Δ.wBP Cm P - 12 * Co.r + (Δ.RP Cm P - Δ.GPreg pr Cm P) ≤ KP := by
  obtain ⟨p₁, p₂, hne, hI, hp₁, hp₂, hports⟩ := Δ.interval_of_not_buffer P (fun hb => hP (Or.inl hb))
  have hI' : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset := hI
  have hPne : (Δ.nodes P).Nonempty :=
    ⟨p₁, by rw [hI', List.mem_toFinset]; exact Walk.start_mem_support _⟩
  have hr : 0 ≤ Co.r := Co.hr.le
  set L := LL Co p₁ p₂ with hLdef
  set N := NN pr Δ P p₁ p₂ with hNdef
  have hL : L ≤ N := Nat.le_add_right _ _
  have hLN : (Co.C.path p₁ p₂).length ≤ N := hL
  set a := MTSPRCE.pathA Co.C p₁ p₂ N with ha
  set b := MTSPRCE.pathA (Cb Cm) p₁ p₂ N with hb
  have ha0 : ∀ z, 0 ≤ a z := MTSPRCE.pathA_nonneg Co.C p₁ p₂ N
  have hb0 : ∀ z, 0 ≤ b z := MTSPRCE.pathA_nonneg (Cb Cm) p₁ p₂ N
  set g₁ := Nat.findGreatest (fun i => MTSPRCE.ps a i ≤ 6 * Co.r) L with hg₁def
  have hex : ∃ i, MTSPRCE.ps a L - MTSPRCE.ps a i ≤ 6 * Co.r := ⟨L, by rw [sub_self]; positivity⟩
  set g₂ := Nat.find hex with hg₂def
  have hg₁ : g₁ ≤ L := Nat.findGreatest_le L
  have hg₂ : g₂ ≤ L := Nat.find_min' hex (by rw [sub_self]; positivity)
  have hlen₁ : MTSPRCE.ps a g₁ ≤ 6 * Co.r := by
    have := Nat.findGreatest_spec (P := fun i => MTSPRCE.ps a i ≤ 6 * Co.r) (Nat.zero_le L)
      (by simp [MTSPRCE.ps, MTSPRCE.sp_zero]; positivity)
    exact this
  have hlen₂ : MTSPRCE.ps a L - MTSPRCE.ps a g₂ ≤ 6 * Co.r := Nat.find_spec hex

  have hposs : ∀ v, Δ.cell v = P → posA Co p₁ p₂ v ≤ (Co.C.path p₁ p₂).length ∧
      (Co.C.path p₁ p₂).getVert (posA Co p₁ p₂ v) = Co.q v := fun v hv => posA_spec Δ P p₁ p₂ hI' hv
  obtain ⟨hK₁, hK₂, hK₁₂⟩ := MTSPRCE.interval_hK Co.C p₁ p₂ hLN Co.q (fun v => Δ.cell v = P)
    (posA Co p₁ p₂) hposs

  have hundp : ∀ p, Δ.Port P p → 3 * Co.r ≤ ∑ f ∈ Δ.guardSeg P p, Cm.Cs.w f := by
    intro p hp
    by_contra h
    exact hund ⟨hP, p, hp, lt_of_not_ge h⟩
  have hund₁ : 3 * Co.r ≤ MTSPRCE.ps b g₁ := by
    refine (hundp p₁ hp₁).trans ?_
    have hsub := guardSeg_sub₁ pr Δ P p₁ p₂ hI' g₁ (fun i hi h => Nat.le_findGreatest hi h)
    rw [min_eq_left hg₁] at hsub
    have hsp : MTSPRCE.sp N g₁ ⊆ MTSPRCE.sp N L := MTSPRCE.sp_mono hg₁
    calc ∑ f ∈ Δ.guardSeg P p₁, Cm.Cs.w f
        ≤ ∑ f ∈ (MTSPRCE.sp N g₁).image (eW pr Δ P p₁ p₂), Cm.Cs.w f := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
          exact eW_nonneg Cm pr Δ P p₁ p₂ (hsp hz)
      _ ≤ ∑ z ∈ MTSPRCE.sp N g₁, b z := sum_image_eW_le Cm pr Δ P p₁ p₂ _ hsp
      _ = MTSPRCE.ps b g₁ := rfl
  have hund₂ : 3 * Co.r ≤ MTSPRCE.ps b L - MTSPRCE.ps b g₂ := by
    refine (hundp p₂ hp₂).trans ?_
    have hsub := guardSeg_sub₂ pr Δ P p₁ p₂ hI' g₂ (fun i _ h => Nat.find_min' hex h)
    have hsp : MTSPRCE.sp N L \ MTSPRCE.sp N g₂ ⊆ MTSPRCE.sp N L := Finset.sdiff_subset
    calc ∑ f ∈ Δ.guardSeg P p₂, Cm.Cs.w f
        ≤ ∑ f ∈ (MTSPRCE.sp N L \ MTSPRCE.sp N g₂).image (eW pr Δ P p₁ p₂), Cm.Cs.w f := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
          exact eW_nonneg Cm pr Δ P p₁ p₂ (hsp hz)
      _ ≤ ∑ z ∈ MTSPRCE.sp N L \ MTSPRCE.sp N g₂, b z := sum_image_eW_le Cm pr Δ P p₁ p₂ _ hsp
      _ = MTSPRCE.ps b L - MTSPRCE.ps b g₂ := MTSPRCE.sum_sp_sdiff b hg₂

  have hclamp : ∀ x y : Fin n, |MTSPRCE.ps b (sig Δ P p₁ p₂ x) - MTSPRCE.ps b (sig Δ P p₁ p₂ y)| ≤
      Cm.Cs.dist (Co.q x) (Co.q y) := by
    intro x y
    obtain ⟨hx1, hx2⟩ := sig_spec Δ P p₁ p₂ hPne hI' x
    obtain ⟨hy1, hy2⟩ := sig_spec Δ P p₁ p₂ hPne hI' y
    refine (abs_ps_le Cm pr Δ P p₁ p₂ hx1 hy1).trans ?_
    rw [hx2, hy2, Cs_dist_eq]
    exact Cb_dist_proj Cm Δ P hPne _ _
  have hfoot : ∀ v, (MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)).val =
      sig Δ P p₁ p₂ (Co.att v) := by
    intro v
    rw [foot_ev, sn_val pr Δ P p₁ p₂ (sig_le Δ P p₁ p₂ _)]

  have halign : ∀ v, Δ.cell v = P →
      |MTSPRCE.ps b (MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)).val -
        MTSPRCE.ps b (posA Co p₁ p₂ v)| ≤ Co.r := by
    intro v hv
    rw [hfoot]
    obtain ⟨hx1, hx2⟩ := sig_spec Δ P p₁ p₂ hPne hI' (Co.att v)
    obtain ⟨hv1, hv2⟩ := posA_spec Δ P p₁ p₂ hI' hv
    have hqv : Co.q v ∈ Δ.nodes P := hv ▸ Δ.hcell' v
    refine (abs_ps_le Cm pr Δ P p₁ p₂ hx1 hv1).trans ?_
    rw [hx2, hv2, ← MTSPGLE.proj_of_mem Co.C Δ.nodes Δ.hconn' hqv]
    refine (Cb_dist_proj Cm Δ P hPne _ _).trans ?_
    rw [← Cs_dist_eq]
    refine (Cm.hdomC _ _).trans ?_
    rw [treeDist_att]
    exact height_le_pf Cm v
  have hdepth : ∀ v, Δ.cell v = P →
      MTSPRCE.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (hwA Cm pr Δ P p₁ p₂)
        (evA pr Δ P p₁ p₂ v) ≤ Co.r := by
    intro v hv
    rw [depth_ev Cm pr Δ P p₁ p₂ hv]
    exact sum_SA_le_r Δ pr P Cm v
  have hguard : ∀ v, Δ.cell v = P →
      (MTSPRCE.ps a (posA Co p₁ p₂ v) ≤ 6 * Co.r ∨
        MTSPRCE.ps a L - MTSPRCE.ps a (posA Co p₁ p₂ v) ≤ 6 * Co.r) →
      MTSPRCE.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (hwA Cm pr Δ P p₁ p₂)
        (evA pr Δ P p₁ p₂ v) = 0 := by
    intro v hv hg
    rw [depth_ev Cm pr Δ P p₁ p₂ hv]
    have hgr : Δ.GuardedReg pr v := by
      refine ⟨by rw [hv]; exact hP, ?_⟩
      rw [hv]
      rcases hg with h | h
      · exact ⟨p₁, hp₁, by rw [hK₁ v hv]; exact h⟩
      · exact ⟨p₂, hp₂, by rw [hK₂ v hv]; exact h⟩
    rw [SA_eq_empty_of_guarded Δ pr P hgr, Finset.sum_empty]
  have hdom : ∀ u v, Δ.cell u = P → Δ.cell v = P →
      ∑ z ∈ symmDiff
          (MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ u))
          (MTSPRCE.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)),
          hwA Cm pr Δ P p₁ p₂ z +
        |MTSPRCE.ps b (MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ u)).val -
          MTSPRCE.ps b (MTSPRCE.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L
            (evA pr Δ P p₁ p₂ v)).val| ≤ I.d u v := by
    intro u v hu hv
    rw [sum_hang_ev Cm pr Δ P p₁ p₂ hu hv, hfoot, hfoot]
    have h1 := hclamp (Co.att u) (Co.att v)
    rw [align_SN_pf Cm (Co.att u) (Co.att v) (att_mem (T := I.T) Co.hullV u).symm
      (att_mem (T := I.T) Co.hullV v).symm] at h1
    have h2 := key_ineq Cm pr Δ P u v
    have h3 := Cm.hS.2 u v
    linarith
  have hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → parA pr Δ P p₁ p₂ z ≠ x) →
      ∃ v, Δ.cell v = P ∧ evA pr Δ P p₁ p₂ v = x := by
    intro x hx _
    obtain ⟨hy, hnd⟩ := dec_spec pr Δ P p₁ p₂ hx
    refine ⟨dec pr Δ P p₁ p₂ x, ((mem_Surv Δ pr P).mp hy).2.2.2.2, ?_⟩
    unfold evA
    rw [if_pos hy, hnd]
  have key := (MTSPRCE.lemma_8_8 L b (hwA Cm pr Δ P p₁ p₂) g₁ g₂ (parA pr Δ P p₁ p₂)
    (hparA pr Δ P p₁ p₂) hb0 (hw_nonneg Cm pr Δ P p₁ p₂) hL (hspineA pr Δ P p₁ p₂) I.d Co.C Co.q
    Δ.nodes Δ.cell P p₁ p₂ hp₁ hp₂ hne hports a (hba Cm pr Δ P p₁ p₂) Co.r hr hg₁ hg₂ hlen₁ hlen₂
    hund₁ hund₂ (evA pr Δ P p₁ p₂) (posA Co p₁ p₂) hK₁ hK₂ hK₁₂ (fun v hv => (hposs v hv).1)
    halign hdepth hguard hdom hleafH).2.2 KP hKP

  have hW : Δ.wP P - Δ.wBP Cm P = MTSPRCE.ps b L := by
    have e1 : Δ.wP P - Δ.wBP Cm P = MTSPRCE.cellWeight (Cb Cm) Δ.nodes P := by
      unfold CellDec.wP CellDec.wBP MTSPRCE.cellWeight
      rw [Finset.sum_sub_distrib, sub_sub_cancel]
      rfl
    rw [e1, MTSPRCE.cellWeight_interval (Cb Cm) Δ.nodes (P := P) (p₁ := p₁) (p₂ := p₂) hI']
    exact (MTSPRCE.interval_dists (Cb Cm) p₁ p₂ hLN).2.2
  rw [sum_hanging Cm pr Δ P p₁ p₂] at key
  rw [RP_sub_GP_eq Δ pr P Cm, hW]
  linarith

end MTSPS8E

end ASM60


section ASM61
-- from Solutions.S8.Final

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n : ℕ} {I : Inst n} {Co : Core I}

theorem claim_8_2_final (Cm : Cmp I Co) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co)
    {ℓ δ βbuf κ : ℝ} (hPD : PortDensity Co dec ℓ δ βbuf κ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) :
    Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f - Co.r * (3 * I.M / ℓ + n * δ) ≤
      avg (fun ω => ∑ P, (dec ω).RP Cm P) := by
  have h1 : ∀ ω, Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f -
      Co.r * (((I.nr.filter (dec ω).Crossing).card : ℝ)) ≤ ∑ P, (dec ω).RP Cm P :=
    fun ω => claim_8_2_det_pf Cm (dec ω)
  have h2 := avg_mono h1
  rw [avg_sub, avg_const, avg_smul] at h2
  have h3 := claim_8_2_prob_pf dec hPD hℓ hδ
  have hr := Co.hr.le
  nlinarith

section Regular
variable (Cm : Cmp I Co) (pr : Par)

theorem lemma_8_3_det_final (Δ : CellDec Co) (hok : ∃ δ, ParOK Co pr δ) (KP : Δ.Idx → ℝ)
    (hKP : ∀ P, ¬ Δ.Contracted pr P → Δ.IsKPBound P (KP P)) :
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P),
        (Δ.wP P - Δ.wBP Cm P + (Δ.RP Cm P - Δ.GPreg pr Cm P)) -
      12 * Co.r * ((Finset.univ.filter (fun P => ¬ Δ.Contracted pr P)).card : ℝ) -
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Damaged pr Cm P), (Δ.RP Cm P - Δ.GPreg pr Cm P) ≤
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), KP P := by
  set Reg := Finset.univ.filter (fun P => ¬ Δ.Contracted pr P) with hReg
  have hdam : Reg.filter (fun P => Δ.Damaged pr Cm P) = Finset.univ.filter (fun P => Δ.Damaged pr Cm P) := by
    ext P; simp only [Reg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have e1 : ∑ P ∈ Finset.univ.filter (fun P => Δ.Damaged pr Cm P), (Δ.RP Cm P - Δ.GPreg pr Cm P) =
      ∑ P ∈ Reg, (if Δ.Damaged pr Cm P then Δ.RP Cm P - Δ.GPreg pr Cm P else 0) := by
    rw [← hdam, Finset.sum_filter]
  have e2 : 12 * Co.r * (Reg.card : ℝ) = ∑ P ∈ Reg, 12 * Co.r := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  have hPc := (Finset.mem_filter.mp hP).2
  have hKPP := hKP P hPc
  have hr : 0 ≤ Co.r := Co.hr.le
  by_cases hd : Δ.Damaged pr Cm P
  · rw [if_pos hd]
    have h1 := KP_ge_wP Δ P (fun hb => hPc (Or.inl hb)) (KP P) hKPP
    have h2 := wBP_nonneg Cm Δ P
    linarith
  · rw [if_neg hd]
    have := lemma_8_8_model_pf Cm pr Δ P hPc hd hok (KP P) hKPP
    linarith

theorem lemma_8_3_final {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P)) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P)) -
      pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 12 * Co.r * (cutLP I.d Co.S / pr.ℓ + κ) -
      n * Co.r * (36 * Co.r / pr.ℓ + δ) ≤
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P) := by
  have hr : 0 ≤ Co.r := Co.hr.le
  have hcount : ∀ ω, ((Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P)).card : ℝ) ≤
      cutLP I.d Co.S / pr.ℓ + κ := by
    intro ω
    refine le_trans ?_ (hPD.int_count ω)
    refine Nat.cast_le.mpr (Finset.card_le_card fun P hP => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CellDec.Contracted, not_or] at hP ⊢
    exact hP.1
  have hdet : ∀ ω,
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) -
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P -
        12 * Co.r * (cutLP I.d Co.S / pr.ℓ + κ) -
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
          ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P) ≤
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P := by
    intro ω
    have h := lemma_8_3_det_final Cm pr (dec ω) ⟨δ, hok⟩ (KP ω) (hKP ω)
    have hc := mul_le_mul_of_nonneg_left (hcount ω) (by linarith : (0 : ℝ) ≤ 12 * Co.r)
    have e : ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) =
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) -
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at h
    linarith
  have ha := avg_mono hdet
  simp only [avg_sub, avg_const] at ha
  have h84 := claim_8_4_pf Cm pr dec hPD hok
  have h87 := claim_8_7_pf Cm pr (fun Δ P hP => claim_8_6_pf Cm pr Δ P hP) dec hPD hok
  linarith

end Regular

end MTSPS8E

end ASM61


section ASM62
-- from Solutions.S8.R2_Model

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

structure FragsR2 {n : ℕ} (I : Inst n) (Co : Core I) where
  Sroot : Finset (Fin n)
  Ssplit : Finset (Fin n)
  parR : Fin n → Fin n
  rank : Fin n → ℕ
  hR : ∀ r ∈ Sroot, parR r = r
  hrank : ∀ v, v ∉ Sroot → rank (parR v) < rank v

  hsubT : ∀ v, v ∉ Sroot → s(v, parR v) ∈ I.E

  hbase : Sroot ∪ Ssplit ⊆ Co.S

  hrootR : I.T.root ∈ Sroot

  tree : MTSP814E.RTree (Fin n)
  htree : ∀ v, v ∉ Sroot → tree.par v = parR v

namespace FragsR2
variable (Fr : FragsR2 I Co)

noncomputable def Fsp : Finset (Fin n) := MTSPFRE.Fsplit Fr.parR Fr.Sroot Fr.Ssplit

noncomputable def ftop (F : Finset (Fin n)) : Fin n :=
  if h : ∃ v ∈ F, Fr.parR v ∉ F then h.choose else Fr.tree.root

noncomputable def froot (F : Finset (Fin n)) : Fin n := Fr.parR (Fr.ftop F)

lemma Sroot_sub_Fsp : Fr.Sroot ⊆ Fr.Fsp := Finset.subset_union_left

end FragsR2

namespace CellDec
variable (Δ : CellDec Co) (Fr : FragsR2 I Co) (pr : Par)

noncomputable def VoR : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ Fr.Fsp ∧ Δ.Contracted pr (Δ.cell v) ∧ ¬ Δ.GuardedCon pr v)

def CFRelR (a b : Fin n) : Prop :=
  a ∈ Δ.VoR Fr pr ∧ b ∈ Δ.VoR Fr pr ∧ Δ.cell a = Δ.cell b ∧ Fr.parR a = b

noncomputable def cfragOfR (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => Relation.EqvGen (Δ.CFRelR Fr pr) u w)

noncomputable def cfragsR : Finset (Finset (Fin n)) := (Δ.VoR Fr pr).image (Δ.cfragOfR Fr pr)

abbrev FIdxR : Type := {F : Finset (Fin n) // F ∈ Δ.cfragsR Fr pr}

noncomputable def FFR (j : Δ.FIdxR Fr pr) : Finset (Fin n) := insert (Fr.froot j.1) j.1
noncomputable def FoR (j : Δ.FIdxR Fr pr) : Fin n := Fr.froot j.1
noncomputable def fcellR (j : Δ.FIdxR Fr pr) : Δ.Idx := Δ.cell (Fr.ftop j.1)

noncomputable def APR (t : Δ.FIdxR Fr pr → Fin n → ℝ) (P : Δ.Idx) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => Δ.fcellR Fr pr j = P), ∑ x, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ)

noncomputable def tauPR (t : Δ.FIdxR Fr pr → Fin n → ℝ) (P : Δ.Idx) : ℝ :=
  MTSP811E.tau (ι := {j : Δ.FIdxR Fr pr // Δ.fcellR Fr pr j = P}) Fr.tree I.d pr.σ
    (fun j => Δ.FFR Fr pr j.1) (fun j => Δ.FoR Fr pr j.1) (fun j => MTSP811E.discretize pr.σ (t j.1))

noncomputable def tauAllR (t : Δ.FIdxR Fr pr → Fin n → ℝ) : ℝ :=
  MTSP811E.tau Fr.tree I.d pr.σ (Δ.FFR Fr pr) (Δ.FoR Fr pr) (fun j => MTSP811E.discretize pr.σ (t j))

noncomputable def LobjR (KP : Δ.Idx → ℝ) (t : Δ.FIdxR Fr pr → Fin n → ℝ) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), KP P +
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.APR Fr pr t P - 2 * Δ.tauPR Fr pr t P)

end CellDec

section FsplitCoreR
variable (Fr : FragsR2 I Co)

theorem fsplit_coreR (v : Fin n) (hv : v ∈ Fr.Fsp) :
    Co.CoreVertex v := by
  by_cases hvS : v ∈ Co.S
  · exact Or.inl hvS
  right
  have hRS : ∀ z ∈ Fr.Sroot, z ∈ Co.S := fun z hz => Fr.hbase (Finset.mem_union_left _ hz)
  unfold FragsR2.Fsp MTSPFRE.Fsplit at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact absurd (hRS v hv) hvS
  obtain ⟨x, hxS, k, hk⟩ := (Finset.mem_filter.mp hv).2
  have hxS' : x ∈ Co.S := Fr.hbase (Finset.mem_union_right _ hxS)
  obtain ⟨w, hwdef, hwsucc⟩ : ∃ w : ℕ → Fin n, (∀ i, w i = Fr.parR^[i] x) ∧
      ∀ i, w (i + 1) = Fr.parR (w i) :=
    ⟨fun i => Fr.parR^[i] x, fun _ => rfl, fun i => Function.iterate_succ_apply' _ _ _⟩
  have hex : ∃ K, w K ∈ Fr.Sroot := by
    obtain ⟨K, hK⟩ := MTSPFRE.reach_root Fr.parR Fr.rank Fr.Sroot Fr.hrank x
    exact ⟨K, by rw [hwdef]; exact hK⟩
  set K := Nat.find hex with hKdef
  have hK : w K ∈ Fr.Sroot := Nat.find_spec hex
  have hlt : ∀ i < K, w i ∉ Fr.Sroot := fun i hi => Nat.find_min hex hi
  have hrk : ∀ i j, i < j → j ≤ K → Fr.rank (w j) < Fr.rank (w i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; rw [hwsucc]; exact Fr.hrank _ (hlt i (by omega))
    | succ j hij ih =>
      intro hj
      rw [hwsucc]
      exact (Fr.hrank _ (hlt j (by omega))).trans (ih (by omega))
  have hinj : ∀ i j, i ≤ K → j ≤ K → w i = w j → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := hrk i j h' hj; rw [h] at this; exact lt_irrefl _ this
    · have := hrk j i h' hi; rw [h] at this; exact lt_irrefl _ this
  have hstay : ∀ d, w (K + d) = w K := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hwsucc, ih, Fr.hR _ hK]
  have hvk : w k = v := by rw [hwdef]; exact hk
  have hkK : k < K := by
    by_contra h
    push Not at h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hvS (hRS _ (by rw [← hvk, hstay]; exact hK))
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hvS (by rw [← hvk, hwdef]; exact hxS')
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩

  obtain ⟨p, q, hpq, hpar⟩ : ∃ p q, ((p = k' ∧ q = k' + 1) ∨ (p = k' + 1 ∧ q = k')) ∧
      I.T.par (w p) = w q := by
    have he := fr_tedge (I := I) (Fr.hsubT _ (hlt k' (by omega)))
    rw [← hwsucc] at he
    rcases he with h | h
    · exact ⟨k', k' + 1, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨k' + 1, k', Or.inr ⟨rfl, rfl⟩, h⟩
  have hpK : p ≤ K := by omega
  have hqK : q ≤ K := by omega
  set y := w p with hydef
  have hyr : y ≠ I.T.root := by
    intro e
    have : w p = w q := by rw [← hpar, ← hydef, e, I.T.par_root]
    have := hinj p q hpK hqK this
    omega

  have hstep : ∀ i, i < K → i ≠ k' → (I.T.IsAnc y (w i) ↔ I.T.IsAnc y (w (i + 1))) := by
    intro i hi hik
    have he := fr_tedge (I := I) (Fr.hsubT _ (hlt i hi))
    rw [← hwsucc] at he
    rcases he with h | h
    · have hyi : w i ≠ y := by
        intro e
        have h1 : p = i := hinj p i hpK (by omega) e.symm
        have h2 : q = i + 1 := hinj q (i + 1) hqK (by omega) (by rw [← hpar, ← e, h])
        omega
      rw [← h]; exact MTSP811E.isAnc_iff_par hyi
    · have hyi : w (i + 1) ≠ y := by
        intro e
        have h1 : p = i + 1 := hinj p (i + 1) hpK (by omega) e.symm
        have h2 : q = i := hinj q i hqK (by omega) (by rw [← hpar, ← e, h])
        omega
      rw [← h]; exact (MTSP811E.isAnc_iff_par hyi).symm
  have hflip : I.T.IsAnc y (w k') ↔ ¬ I.T.IsAnc y (w (k' + 1)) := by
    have hyy : I.T.IsAnc y (w p) := isAnc_refl _
    have hyq : ¬ I.T.IsAnc y (w q) := by
      rw [← hpar]; exact MTSP811E.not_isAnc_par hyr
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hyq, fun _ => hyy⟩
    · exact ⟨fun h => absurd h hyq, fun h => absurd hyy h⟩
  have hchain : ∀ i j, i ≤ j → j ≤ K → (k' < i ∨ j ≤ k') →
      (I.T.IsAnc y (w i) ↔ I.T.IsAnc y (w j)) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _ _; exact Iff.rfl
    | succ j hij ih =>
      intro hjK hside
      exact (ih (by omega) (by omega)).trans (hstep j (by omega) (by omega))
  have h0 := hchain 0 k' (Nat.zero_le _) (by omega) (Or.inr le_rfl)
  have h1 := hchain (k' + 1) K (by omega) le_rfl (Or.inl (by omega))
  have hx0 : w 0 = x := by rw [hwdef]; rfl
  rw [hx0] at h0
  have hsd : y ∈ symmDiff (I.T.anc x) (I.T.anc (w K)) := by
    rw [Finset.mem_symmDiff, mem_anc, mem_anc]
    by_cases hyx : I.T.IsAnc y x
    · left
      exact ⟨⟨hyr, hyx⟩, fun h => (hflip.mp (h0.mp hyx)) (h1.mpr h.2)⟩
    · right
      refine ⟨⟨hyr, ?_⟩, fun h => hyx h.2⟩
      by_contra hyK
      exact hyx (h0.mpr (hflip.mpr fun h => hyK (h1.mp h)))
  refine ⟨MTSP811E.edgeOf I.T y, Finset.mem_filter.mpr ⟨I.hTE ▸ MTSP811E.edgeOf_mem hyr, x, hxS', w K,
    hRS _ hK, ?_⟩, ?_⟩
  · rw [← I.hTE, MTSP811E.pathEdges_eq]
    exact Finset.mem_image_of_mem _ hsd
  · show v ∈ s(y, I.T.par y)
    rw [hydef, hpar, ← hvk]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _

end FsplitCoreR

theorem flip_hull (Fr : FragsR2 I Co) {v : Fin n} (hvR : v ∉ Fr.Sroot) (hne : Fr.parR v ≠ I.T.par v) :
    MTSP811E.edgeOf I.T v ∈ hull I.E Fr.Sroot ∧ MTSP811E.edgeOf I.T (Fr.parR v) ∈ hull I.E Fr.Sroot := by
  have hdown : I.T.par (Fr.parR v) = v := by
    rcases fr_tedge (I := I) (Fr.hsubT v hvR) with h | h
    · exact absurd h.symm hne
    · exact h
  set w0 := Fr.parR v with hw0
  have hvroot : v ≠ I.T.root := fun h => hvR (h ▸ Fr.hrootR)
  have hw0r : w0 ≠ I.T.root := by
    intro e; rw [e, I.T.par_root] at hdown; exact hvroot hdown.symm

  have key : ∀ (N : ℕ) (w : Fin n), Fr.rank w = N → I.T.IsAnc w0 w → ∃ r ∈ Fr.Sroot, I.T.IsAnc w0 r := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w hN hw
      by_cases hwR : w ∈ Fr.Sroot
      · exact ⟨w, hwR, hw⟩
      have hlt : Fr.rank (Fr.parR w) < N := hN ▸ Fr.hrank w hwR
      rcases fr_tedge (I := I) (Fr.hsubT w hwR) with h | h
      · by_cases hww : w = w0
        ·
          exfalso
          have hw0R : w0 ∉ Fr.Sroot := by rw [← hww]; exact hwR
          have h3 : Fr.parR w0 = v := by rw [← hww, ← h, hww, hdown]
          have h2 : Fr.rank (Fr.parR w0) < Fr.rank w0 := Fr.hrank w0 hw0R
          rw [h3] at h2
          have h1 : Fr.rank (Fr.parR v) < Fr.rank v := Fr.hrank v hvR
          exact lt_irrefl _ (h1.trans h2)
        · exact ih _ hlt _ rfl (h ▸ isAnc_par_of_ne hw (Ne.symm hww))
      · have hwp : I.T.IsAnc w (Fr.parR w) := by
          have := isAnc_par (T := I.T) (Fr.parR w); rwa [h] at this
        exact ih _ hlt _ rfl (isAnc_trans hw hwp)
  obtain ⟨r, hr, hw0r'⟩ := key _ w0 rfl (isAnc_refl _)
  have hvr : I.T.IsAnc v r := isAnc_trans (hdown ▸ isAnc_par w0) hw0r'
  exact ⟨mem_hull_of_anc Fr.hrootR hr (mem_anc.mpr ⟨hvroot, hvr⟩),
    mem_hull_of_anc Fr.hrootR hr (mem_anc.mpr ⟨hw0r, hw0r'⟩)⟩

lemma hullR_sub_hullV (Fr : FragsR2 I Co) {y : Fin n} (hy : y ≠ I.T.root)
    (h : MTSP811E.edgeOf I.T y ∈ hull I.E Fr.Sroot) : y ∈ Co.hullV :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, hull_mono (I := I)
    (fun z hz => Finset.mem_union_left _ (Fr.hbase (Finset.mem_union_left _ hz))) h⟩

namespace CellDec
variable (Δ : CellDec Co) (Fr : FragsR2 I Co) (pr : Par)

lemma eqvGen_VoR {a b : Fin n} (h : Relation.EqvGen (Δ.CFRelR Fr pr) a b) :
    a = b ∨ (a ∈ Δ.VoR Fr pr ∧ b ∈ Δ.VoR Fr pr) := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨hxy.1, hxy.2.1⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih => rcases ih with h | h
                     · exact Or.inl h.symm
                     · exact Or.inr ⟨h.2, h.1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · rcases ih2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr ⟨h1.1, h2.2⟩

lemma mem_cfragsR {F : Finset (Fin n)} (hF : F ∈ Δ.cfragsR Fr pr) :
    ∃ u ∈ Δ.VoR Fr pr, F = Δ.cfragOfR Fr pr u := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hF
  exact ⟨u, hu, rfl⟩

lemma cfrag_subset_VoR (j : Δ.FIdxR Fr pr) : j.1 ⊆ Δ.VoR Fr pr := by
  obtain ⟨u, hu, hj⟩ := Δ.mem_cfragsR Fr pr j.2
  intro w hw
  rw [hj] at hw
  rcases Δ.eqvGen_VoR Fr pr (Finset.mem_filter.mp hw).2 with rfl | h
  · exact hu
  · exact h.2

lemma cfrag_nonemptyR (j : Δ.FIdxR Fr pr) : j.1.Nonempty := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfragsR Fr pr j.2
  exact ⟨u, by rw [hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl u⟩⟩

lemma cfrag_disjointR {i j : Δ.FIdxR Fr pr} (hij : i ≠ j) : Disjoint i.1 j.1 := by
  obtain ⟨u, -, hi⟩ := Δ.mem_cfragsR Fr pr i.2
  obtain ⟨u', -, hj⟩ := Δ.mem_cfragsR Fr pr j.2
  rw [Finset.disjoint_left]
  intro w hwi hwj
  apply hij
  apply Subtype.ext
  rw [hi] at hwi ⊢; rw [hj] at hwj ⊢
  have h1 := (Finset.mem_filter.mp hwi).2
  have h2 := (Finset.mem_filter.mp hwj).2
  have huu : Relation.EqvGen (Δ.CFRelR Fr pr) u u' := h1.trans _ _ _ (h2.symm _ _)
  ext z
  simp only [cfragOfR, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (huu.symm _ _).trans _ _ _ h, fun h => huu.trans _ _ _ h⟩

lemma VoR_notSroot {v : Fin n} (hv : v ∈ Δ.VoR Fr pr) : v ∉ Fr.Sroot := fun h =>
  (Finset.mem_filter.mp hv).2.1 (Fr.Sroot_sub_Fsp h)

lemma VoR_tree {v : Fin n} (hv : v ∈ Δ.VoR Fr pr) : Fr.tree.par v = Fr.parR v :=
  Fr.htree v (Δ.VoR_notSroot Fr pr hv)

lemma VoR_ne_root {v : Fin n} (hv : v ∈ Δ.VoR Fr pr) : v ≠ I.T.root := fun h =>
  Δ.VoR_notSroot Fr pr hv (h ▸ Fr.hrootR)

lemma exists_topR (j : Δ.FIdxR Fr pr) : ∃ v ∈ j.1, Fr.parR v ∉ j.1 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k, ∀ v, Fr.rank v = k → v ∈ j.1 → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk hv
      have hR := Δ.VoR_notSroot Fr pr (Δ.cfrag_subset_VoR Fr pr j hv)
      exact ih _ (hvk ▸ Fr.hrank v hR) (Fr.parR v) rfl (hcon v hv)
  obtain ⟨v, hv⟩ := Δ.cfrag_nonemptyR Fr pr j
  exact key _ v rfl hv

lemma ftop_memR (j : Δ.FIdxR Fr pr) : Fr.ftop j.1 ∈ j.1 := by
  have hex := Δ.exists_topR Fr pr j
  unfold FragsR2.ftop; rw [dif_pos hex]; exact hex.choose_spec.1

lemma ftop_par_not_memR (j : Δ.FIdxR Fr pr) : Fr.parR (Fr.ftop j.1) ∉ j.1 := by
  have hex := Δ.exists_topR Fr pr j
  unfold FragsR2.ftop; rw [dif_pos hex]; exact hex.choose_spec.2

lemma fcell_contractedR (j : Δ.FIdxR Fr pr) : Δ.Contracted pr (Δ.fcellR Fr pr j) :=
  (Finset.mem_filter.mp (Δ.cfrag_subset_VoR Fr pr j (Δ.ftop_memR Fr pr j))).2.2.1

lemma FF_erase_subsetR (j : Δ.FIdxR Fr pr) : (Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j) ⊆ j.1 := by
  intro y hy
  obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
  rcases Finset.mem_insert.mp hy with h | h
  · exact absurd h hne
  · exact h

lemma cfrag_eqvR (j : Δ.FIdxR Fr pr) {a b : Fin n} (ha : a ∈ j.1) (hb : b ∈ j.1) :
    Relation.EqvGen (Δ.CFRelR Fr pr) a b := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfragsR Fr pr j.2
  rw [hj] at ha hb
  exact ((Finset.mem_filter.mp ha).2.symm _ _).trans _ _ _ (Finset.mem_filter.mp hb).2

lemma cfrag_closedR (j : Δ.FIdxR Fr pr) {a b : Fin n} (ha : a ∈ j.1)
    (h : Δ.CFRelR Fr pr a b ∨ Δ.CFRelR Fr pr b a) : b ∈ j.1 := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfragsR Fr pr j.2
  rw [hj] at ha ⊢
  have h1 := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases h with h | h
  · exact h1.trans _ _ _ (Relation.EqvGen.rel _ _ h)
  · exact h1.trans _ _ _ ((Relation.EqvGen.rel _ _ h).symm _ _)

lemma isAnc_iff_of_eqvR {v : Fin n} (hv : ∀ b, ¬ Δ.CFRelR Fr pr v b) {x y : Fin n}
    (h : Relation.EqvGen (Δ.CFRelR Fr pr) x y) : Fr.tree.IsAnc v x ↔ Fr.tree.IsAnc v y := by
  induction h with
  | rel a b hab =>
    have hav : a ≠ v := by rintro rfl; exact hv b hab
    have hp : Fr.tree.par a = b := (Δ.VoR_tree Fr pr hab.1).trans hab.2.2.2
    rw [← hp]; exact MTSP811E.isAnc_iff_par hav
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma no_rel_of_topR (j : Δ.FIdxR Fr pr) {v : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1) :
    ∀ b, ¬ Δ.CFRelR Fr pr v b := by
  intro b hb
  have hbj := Δ.cfrag_closedR Fr pr j hv (Or.inl hb)
  rw [← hb.2.2.2] at hbj
  exact hp hbj

lemma anc_of_topR (j : Δ.FIdxR Fr pr) {v w : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1)
    (hw : w ∈ j.1) : Fr.tree.IsAnc v w :=
  (Δ.isAnc_iff_of_eqvR Fr pr (Δ.no_rel_of_topR Fr pr j hv hp) (Δ.cfrag_eqvR Fr pr j hv hw)).mp
    (isAnc_refl v)

lemma ftop_ancR (j : Δ.FIdxR Fr pr) {w : Fin n} (hw : w ∈ j.1) : Fr.tree.IsAnc (Fr.ftop j.1) w :=
  Δ.anc_of_topR Fr pr j (Δ.ftop_memR Fr pr j) (Δ.ftop_par_not_memR Fr pr j) hw

lemma top_uniqueR (j : Δ.FIdxR Fr pr) {v : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1) :
    v = Fr.ftop j.1 :=
  isAnc_antisymm (Δ.anc_of_topR Fr pr j hv hp (Δ.ftop_memR Fr pr j)) (Δ.ftop_ancR Fr pr j hv)

lemma FoR_eq (j : Δ.FIdxR Fr pr) : Δ.FoR Fr pr j = Fr.tree.par (Fr.ftop j.1) :=
  (Δ.VoR_tree Fr pr (Δ.cfrag_subset_VoR Fr pr j (Δ.ftop_memR Fr pr j))).symm

lemma FoR_not_mem (j : Δ.FIdxR Fr pr) : Δ.FoR Fr pr j ∉ j.1 := Δ.ftop_par_not_memR Fr pr j

lemma mem_of_mem_FFR (j : Δ.FIdxR Fr pr) {x : Fin n} (hx : x ∈ Δ.FFR Fr pr j) (hne : x ≠ Δ.FoR Fr pr j) :
    x ∈ j.1 :=
  (Finset.mem_insert.mp hx).resolve_left hne

lemma par_memR (j : Δ.FIdxR Fr pr) {v : Fin n} (hv : v ∈ j.1) (hne : v ≠ Fr.ftop j.1) :
    Fr.parR v ∈ j.1 := by
  by_contra h; exact hne (Δ.top_uniqueR Fr pr j hv h)

end CellDec

section Shape
variable (Fr : FragsR2 I Co) (pr : Par) (Δ : CellDec Co)

theorem frag_shapeR :
    (Pairwise fun i j : Δ.FIdxR Fr pr => Disjoint ((Δ.FFR Fr pr i).erase (Δ.FoR Fr pr i))
      ((Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j))) ∧
    (∀ j, Δ.FoR Fr pr j ∈ Δ.FFR Fr pr j) ∧
    (∀ j, ∀ x ∈ Δ.FFR Fr pr j, x ≠ Δ.FoR Fr pr j → Fr.tree.par x ∈ Δ.FFR Fr pr j) ∧
    (∀ j, ∀ x ∈ Δ.FFR Fr pr j, Fr.tree.IsAnc (Δ.FoR Fr pr j) x) ∧
    (∀ j, ∀ x ∈ Δ.FFR Fr pr j, x ≠ Δ.FoR Fr pr j → s(x, Fr.tree.par x) ∈ MTSP811E.edges I.T) := by
  refine ⟨fun i j hij => ?_, fun j => Finset.mem_insert_self _ _, fun j x hx hne => ?_, fun j x hx => ?_,
    fun j x hx hne => ?_⟩
  · exact Finset.disjoint_of_subset_left (Δ.FF_erase_subsetR Fr pr i)
      (Finset.disjoint_of_subset_right (Δ.FF_erase_subsetR Fr pr j) (Δ.cfrag_disjointR Fr pr hij))
  · have hxj := Δ.mem_of_mem_FFR Fr pr j hx hne
    rw [Δ.VoR_tree Fr pr (Δ.cfrag_subset_VoR Fr pr j hxj)]
    by_cases ht : x = Fr.ftop j.1
    · rw [ht]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Δ.par_memR Fr pr j hxj ht)
  · by_cases hne : x = Δ.FoR Fr pr j
    · rw [hne]; exact isAnc_refl _
    · rw [Δ.FoR_eq Fr pr j]
      exact isAnc_trans (isAnc_par _) (Δ.ftop_ancR Fr pr j (Δ.mem_of_mem_FFR Fr pr j hx hne))
  · have hxj := Δ.mem_of_mem_FFR Fr pr j hx hne
    have hxV := Δ.cfrag_subset_VoR Fr pr j hxj
    rw [Δ.VoR_tree Fr pr hxV, I.hTE]
    exact Fr.hsubT x (Δ.VoR_notSroot Fr pr hxV)

end Shape

end MTSPS8E

end ASM62


section ASM63
-- from Solutions.S8.R2_Det

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

lemma dist_up_le (Cm : Cmp I Co) (pr : Par) {a v : Fin n} (hav : I.T.IsAnc a v)
    (hpath : ∀ y ∈ I.T.up a v, y ∉ Co.hullV) :
    pr.σ * (I.T.dist (Cm.Udisc pr.σ) v a : ℝ) ≤ Co.r := by
  have hset : ∀ y, ((y ∈ I.T.anc v ∧ y ∉ I.T.anc a) ∨ (y ∈ I.T.anc a ∧ y ∉ I.T.anc v)) ↔
      y ∈ I.T.up a v := by
    intro y
    rw [mem_anc, mem_anc, mem_up]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩
      · exact absurd ⟨h1, isAnc_trans h2 hav⟩ h3
    · rintro ⟨h1, h2, h3⟩
      exact Or.inl ⟨⟨h1, h2⟩, fun h => h3 h.2⟩
  have hdist : (I.T.dist (Cm.Udisc pr.σ) v a : ℝ) = ∑ y ∈ I.T.up a v, (Cm.Udisc pr.σ y : ℝ) := by
    unfold RTree.dist
    rw [Nat.cast_sum]
    refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
    exact (@Finset.mem_symmDiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).trans (hset y)
  rw [hdist, Finset.mul_sum]
  have hfl : ∀ y ∈ I.T.up a v, pr.σ * (Cm.Udisc pr.σ y : ℝ) ≤ Cm.ws y := by
    intro y hy
    have hσ : 0 ≤ pr.σ ∨ pr.σ < 0 := le_or_gt 0 pr.σ
    have h0 := (ws_bounds Cm y (mem_up.mp hy).1).1
    unfold Cmp.Udisc
    rcases hσ with hσ | hσ
    · rcases hσ.lt_or_eq with hσ | hσ
      · have := Nat.floor_le (div_nonneg h0 hσ.le)
        calc pr.σ * (⌊Cm.ws y / pr.σ⌋₊ : ℝ) ≤ pr.σ * (Cm.ws y / pr.σ) :=
              mul_le_mul_of_nonneg_left this hσ.le
          _ = Cm.ws y := by field_simp
      · rw [← hσ]; simpa using h0
    · have : Cm.ws y / pr.σ ≤ 0 := div_nonpos_of_nonneg_of_nonpos h0 hσ.le
      rw [Nat.floor_eq_zero.mpr (by linarith)]; simpa using h0
  have hsub : I.T.up a v ⊆ I.T.up (Co.att v) v := by
    intro y hy
    have hyH : y ∉ Co.hullV := hpath y hy
    obtain ⟨hyr, hyv, -⟩ := mem_up.mp hy
    refine mem_up.mpr ⟨hyr, hyv, fun h => ?_⟩
    rcases att_mem (T := I.T) Co.hullV v with h' | h'
    · exact hyH (fr_hullV_anc h' h hyr)
    · rw [Core.att, h'] at h; exact hyr (eq_root_of_isAnc_root h)
  calc ∑ y ∈ I.T.up a v, pr.σ * (Cm.Udisc pr.σ y : ℝ) ≤ ∑ y ∈ I.T.up a v, Cm.ws y :=
        Finset.sum_le_sum hfl
    _ ≤ ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ =>
          (ws_bounds Cm y (mem_up.mp hy).1).1
    _ ≤ Co.r := height_le_pf Cm v

section Contracted
variable (Cm : Cmp I Co) (Fr : FragsR2 I Co) (pr : Par) (Δ : CellDec Co)

lemma notH_VoR {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) : x ∈ Δ.VoR Fr pr := by
  have hxh := notH_hullV pr Δ hxH
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hF => ?_, ?_, fun hg => ?_⟩
  · rcases fr_core_hull (fsplit_coreR Fr x hF) with h | h
    · exact hxh h
    · exact hx h
  · by_contra hc
    exact hxH (Zreg_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, hc, self_mem_up_att hx hxh⟩))
  · exact hxH (Zg'_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, hg, Or.inr ⟨⟨hx, hxh⟩, Or.inl rfl⟩⟩))

lemma notH_agree {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) : Fr.parR x = I.T.par x := by
  by_contra h
  have hxR := Δ.VoR_notSroot Fr pr (notH_VoR Fr pr Δ hx hxH)
  exact hxH (hullV_sub_H pr Δ (hullR_sub_hullV Fr hx (flip_hull Fr hxR h).1))

lemma notH_relR {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) (hp : I.T.par x ∈ Δ.VoR Fr pr) :
    Δ.CFRelR Fr pr x (I.T.par x) :=
  ⟨notH_VoR Fr pr Δ hx hxH, hp, Subtype.ext (notH_cell pr Δ hx hxH), notH_agree Fr pr Δ hx hxH⟩

theorem H_disR : ∀ j, ∀ x ∈ Δ.FFR Fr pr j, x ≠ Δ.FoR Fr pr j → Fr.tree.par x ≠ I.T.par x →
    x ∈ Δ.H pr ∧ Fr.tree.par x ∈ Δ.H pr := by
  intro j x hx hxo hne
  have hxj := Δ.mem_of_mem_FFR Fr pr j hx hxo
  have hxV := Δ.cfrag_subset_VoR Fr pr j hxj
  rw [Δ.VoR_tree Fr pr hxV] at hne ⊢
  obtain ⟨h1, h2⟩ := flip_hull Fr (Δ.VoR_notSroot Fr pr hxV) hne
  have hxr := Δ.VoR_ne_root Fr pr hxV
  have hpr : Fr.parR x ≠ I.T.root := by
    intro e
    have hE := (Finset.mem_filter.mp h2).1
    rw [e, ← I.hTE] at hE
    exact MTSP811E.edgeOf_root_not_mem hE
  exact ⟨hullV_sub_H pr Δ (hullR_sub_hullV Fr hxr h1), hullV_sub_H pr Δ (hullR_sub_hullV Fr hpr h2)⟩

theorem H_hH1R : ∀ x, x ≠ I.T.root → x ∉ Δ.H pr → ∃ j, x ∈ Δ.FFR Fr pr j ∧ x ≠ Δ.FoR Fr pr j := by
  intro x hx hxH
  have hxV := notH_VoR Fr pr Δ hx hxH
  let j : Δ.FIdxR Fr pr := ⟨Δ.cfragOfR Fr pr x, Finset.mem_image_of_mem _ hxV⟩
  have hxj : x ∈ j.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl x⟩
  exact ⟨j, Finset.mem_insert_of_mem hxj, fun h => Δ.FoR_not_mem Fr pr j (h ▸ hxj)⟩

lemma upH_of_mem {b : Fin n} (hb : b ∈ Δ.H pr ∨ b = I.T.root) :
    ∀ y, y ≠ I.T.root → I.T.IsAnc y b → y ∈ Δ.H pr := by
  intro y hyr hyb
  rcases hb with hb | hb
  · exact mem_of_upClosed (H_up_pf pr Δ) hb hyb hyr
  · rw [hb] at hyb; exact absurd (eq_root_of_isAnc_root hyb) hyr

theorem H_hH2R : ∀ j b c, s(b, c) ∈ MTSP811E.edges I.T → b ∈ Δ.FFR Fr pr j → c ∉ Δ.FFR Fr pr j →
    ∀ y ∈ Fr.tree.up (Δ.FoR Fr pr j) b, y ∈ Δ.H pr := by
  intro j b c hbc hb hc
  obtain ⟨hF, ho, hFpar', hFo', hlink⟩ := frag_shapeR Fr pr Δ
  by_cases hbo : b = Δ.FoR Fr pr j
  · intro y hy; rw [hbo, up_self] at hy; exact absurd hy (Finset.notMem_empty _)
  have hbj := Δ.mem_of_mem_FFR Fr pr j hb hbo
  have hbV := Δ.cfrag_subset_VoR Fr pr j hbj
  have hT : ∀ y, y ≠ I.T.root → I.T.IsAnc y b → y ∈ Δ.H pr := by
    obtain ⟨z, hz, hze⟩ := MTSP811E.mem_edges.mp hbc
    rcases Sym2.eq_iff.mp hze with ⟨rfl, hpz⟩ | ⟨rfl, hpz⟩
    ·
      refine upH_of_mem pr Δ (Or.inl ?_)
      by_contra hbH
      apply hc
      rw [← hpz, ← notH_agree Fr pr Δ hz hbH, ← Δ.VoR_tree Fr pr hbV]
      exact hFpar' j _ hb hbo
    ·
      have hcH : z ∈ Δ.H pr := by
        by_contra hcH
        have hrel := notH_relR Fr pr Δ hz hcH (hpz ▸ hbV)
        exact hc (Finset.mem_insert_of_mem (Δ.cfrag_closedR Fr pr j hbj (Or.inr (hpz ▸ hrel))))
      by_cases hbr : b = I.T.root
      · exact upH_of_mem pr Δ (Or.inr hbr)
      · exact upH_of_mem pr Δ (Or.inl (hpz ▸ H_up_pf pr Δ z hcH (hpz ▸ hbr)))
  exact MTSPR2.up'_sub_H (hFpar' j) (hFo' j) (MTSPR2.link' (hFpar' j) (hFo' j) (hlink j)) hb hT
    (fun x hx hxo h => (H_disR Fr pr Δ j x hx hxo h).1)

theorem hHrootR : ∀ i j : Δ.FIdxR Fr pr, i ≠ j → Δ.FoR Fr pr i ∈ (Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j) →
    ∀ x ∈ Δ.FFR Fr pr i, x ≠ Δ.FoR Fr pr i → Fr.tree.par x = Δ.FoR Fr pr i → x ∈ Δ.H pr := by
  intro i j _ hoj x hx hxo hpx
  have hxi := Δ.mem_of_mem_FFR Fr pr i hx hxo
  have hxV := Δ.cfrag_subset_VoR Fr pr i hxi
  have hoV : Δ.FoR Fr pr i ∈ Δ.VoR Fr pr := Δ.cfrag_subset_VoR Fr pr j (Δ.FF_erase_subsetR Fr pr j hoj)
  by_contra hxH
  have hxr := Δ.VoR_ne_root Fr pr hxV
  have hT : I.T.par x = Δ.FoR Fr pr i := by
    rw [← notH_agree Fr pr Δ hxr hxH, ← Δ.VoR_tree Fr pr hxV, hpx]
  have hrel := notH_relR Fr pr Δ hxr hxH (hT ▸ hoV)
  have := Δ.cfrag_closedR Fr pr i hxi (Or.inl hrel)
  rw [hT] at this
  exact Δ.FoR_not_mem Fr pr i this

theorem H_hH3R : ∀ j, ∀ v ∈ Δ.FFR Fr pr j, ∃ a ∈ Δ.FFR Fr pr j,
    (∀ y ∈ Fr.tree.up (Δ.FoR Fr pr j) a, y ∈ Δ.H pr) ∧
    pr.σ * (I.T.dist (Cm.Udisc pr.σ) v a : ℝ) ≤ Co.r := by
  intro j v hv
  obtain ⟨hF, ho, hFpar', hFo', hlink⟩ := frag_shapeR Fr pr Δ
  set o := Δ.FoR Fr pr j with hodef
  set H' := insert o (Δ.H pr) with hH'
  obtain ⟨a, hadef⟩ : ∃ a, a = I.T.att H' v := ⟨_, rfl⟩
  have hav : I.T.IsAnc a v := hadef ▸ att_isAnc _ _
  have hamem : a ∈ H' ∨ a = I.T.root := hadef ▸ att_mem _ _
  have hpath : ∀ y ∈ I.T.up a v, y ∉ H' := fun y hy => not_mem_of_mem_up_att (hadef ▸ hy)
  have haF : a ∈ Δ.FFR Fr pr j := by
    by_cases hvo : v = o
    · have : a = o := by
        rw [hadef, hvo]
        exact att_unique (isAnc_refl _) (Or.inl (Finset.mem_insert_self _ _))
          (fun y hy => by rw [up_self] at hy; exact absurd hy (Finset.notMem_empty _))
      rw [this]; exact ho j
    have hvj := Δ.mem_of_mem_FFR Fr pr j hv hvo
    by_cases haj : a ∈ j.1
    · exact Finset.mem_insert_of_mem haj
    obtain ⟨z, hzv, hzS, hpS, hapz⟩ := first_entry (T := I.T) (y := a) (v := v) (Finset.univ \ j.1)
      (by simp [Finset.mem_sdiff, haj]) (by simp [hvj]) hav
    have hzj : z ∈ j.1 := by simpa using hzS
    have hpj : I.T.par z ∉ j.1 := by simpa using hpS
    have hzV := Δ.cfrag_subset_VoR Fr pr j hzj
    have hzr := Δ.VoR_ne_root Fr pr hzV
    have hzup : z ∈ I.T.up a v := mem_up.mpr ⟨hzr, hzv, fun h =>
      hzr (eq_root_of_isAnc_par (isAnc_trans h hapz))⟩
    have hzH : z ∉ Δ.H pr := fun h => hpath z hzup (Finset.mem_insert_of_mem h)
    have hag := notH_agree Fr pr Δ hzr hzH
    have hzt : z = Fr.ftop j.1 := by
      by_contra hne; exact hpj (hag ▸ Δ.par_memR Fr pr j hzj hne)
    have hpo : I.T.par z = o := by rw [← hag, hzt]; rfl
    by_contra haF
    have hpa : I.T.par z ≠ a := fun e => haF (e ▸ hpo ▸ ho j)
    have hpr : I.T.par z ≠ I.T.root := by
      intro e; apply hpa; rw [e]; exact (eq_root_of_isAnc_root (e ▸ hapz)).symm
    exact hpath _ (mem_up.mpr ⟨hpr, isAnc_trans (isAnc_par z) hzv, fun h => hpa (isAnc_antisymm h hapz)⟩)
      (hpo ▸ Finset.mem_insert_self _ _)
  refine ⟨a, haF, ?_, dist_up_le Cm pr hav fun y hy h => hpath y hy
    (Finset.mem_insert_of_mem (hullV_sub_H pr Δ h))⟩
  rcases hamem with h | h
  · rcases Finset.mem_insert.mp h with h | h
    · intro y hy; rw [h, up_self] at hy; exact absurd hy (Finset.notMem_empty _)
    · exact MTSPR2.up'_sub_H (hFpar' j) (hFo' j) (MTSPR2.link' (hFpar' j) (hFo' j) (hlink j)) haF
        (upH_of_mem pr Δ (Or.inl h)) (fun x hx hxo h => (H_disR Fr pr Δ j x hx hxo h).1)
  · exact MTSPR2.up'_sub_H (hFpar' j) (hFo' j) (MTSPR2.link' (hFpar' j) (hFo' j) (hlink j)) haF
      (upH_of_mem pr Δ (Or.inr h)) (fun x hx hxo h => (H_disR Fr pr Δ j x hx hxo h).1)

theorem A_H_leR (hσ : 0 < pr.σ) (t : Δ.FIdxR Fr pr → Fin n → ℝ)
    (ht : ∀ j, MTSP811E.AdmissibleR Fr.tree I.d (Δ.FFR Fr pr j) (Δ.FoR Fr pr j) pr.lam Co.r (t j)) :
    ∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ) ≤ I.M := by
  obtain ⟨hF, ho, hFpar', hFo', hlink⟩ := frag_shapeR Fr pr Δ
  rw [Finset.sum_comm]
  set X := (Δ.H pr).filter (fun x => ∃ j, x ∈ (Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j)) with hX
  have hzero : ∀ j x, x ∉ (Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j) →
      pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ) = 0 := by
    intro j x hx
    unfold MTSP811E.discretize
    rw [(ht j).1 x hx]; simp
  have hx : ∀ x ∈ Δ.H pr, ∑ j, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ) ≤
      if x ∈ X then I.d x (Fr.tree.par x) else 0 := by
    intro x hxH
    by_cases hex : ∃ j, x ∈ (Δ.FFR Fr pr j).erase (Δ.FoR Fr pr j)
    · obtain ⟨j0, hj0⟩ := hex
      rw [if_pos (Finset.mem_filter.mpr ⟨hxH, j0, hj0⟩), Finset.sum_eq_single j0]
      · obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hj0
        have hxr := MTSPR2.ne_root'' (hFo' j0) hxF hxo
        have h0 := ((ht j0).2.1 x hxr)
        have := Nat.floor_le (div_nonneg h0.1 hσ.le)
        unfold MTSP811E.discretize
        calc pr.σ * (⌊t j0 x / pr.σ⌋₊ : ℝ) ≤ pr.σ * (t j0 x / pr.σ) := mul_le_mul_of_nonneg_left this hσ.le
          _ = t j0 x := by field_simp
          _ ≤ _ := h0.2
      · intro j _ hj
        exact hzero j x fun hxj => Finset.disjoint_left.mp (hF hj) hxj hj0
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ => hzero j x (hex j)]
      split_ifs <;> simp [d_nonneg]
  refine (Finset.sum_le_sum hx).trans ?_
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hXE : X.image (MTSP811E.edgeOf Fr.tree) ⊆ I.E := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hxo, hxF⟩ := Finset.mem_erase.mp hj
    rw [← I.hTE]; exact hlink j x hxF hxo
  calc ∑ x ∈ X, I.d x (Fr.tree.par x)
      = ∑ e ∈ X.image (MTSP811E.edgeOf Fr.tree), DoublingMST.edgeCost I.d e := by
        rw [Finset.sum_image fun a _ b _ h => MTSP811E.edgeOf_injective h]
        exact Finset.sum_congr rfl fun x _ => (MTSP811E.edgeCost_edgeOf I.d I.symm x).symm
    _ ≤ ∑ e ∈ I.E, DoublingMST.edgeCost I.d e :=
        Finset.sum_le_sum_of_subset_of_nonneg hXE fun e _ _ => MTSPR2.edgeCost_nonneg I.d d_nonneg e
    _ ≤ I.M := I.treeWeight_le_M

theorem sum_APR (t : Δ.FIdxR Fr pr → Fin n → ℝ) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.APR Fr pr t P =
      ∑ j, ∑ x, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ) := by
  unfold CellDec.APR
  exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Δ.fcell_contractedR Fr pr j⟩) _

theorem tau_splitR (hσ : 0 < pr.σ) (t : Δ.FIdxR Fr pr → Fin n → ℝ) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauPR Fr pr t P ≤ Δ.tauAllR Fr pr t := by
  set N : Δ.FIdxR Fr pr → Fin n → ℕ := fun j => MTSP811E.discretize pr.σ (t j)
  set Cov := {y | MTSP811E.IsFracCover Fr.tree I.d pr.σ (Δ.FFR Fr pr) (Δ.FoR Fr pr) N y}

  have key : ∀ y ∈ Cov, ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauPR Fr pr t P ≤
      pr.σ * ∑ s ∈ allSegs N, y s := by
    intro y hy
    have hP : ∀ P, Δ.tauPR Fr pr t P ≤
        pr.σ * ∑ j ∈ Finset.univ.filter (fun j => Δ.fcellR Fr pr j = P), ∑ p ∈ segsOf (N j), y (j, p) := by
      intro P
      set yP : {j : Δ.FIdxR Fr pr // Δ.fcellR Fr pr j = P} × Fin n × ℕ → ℝ := fun s => y (s.1.1, s.2)
      have hcov : MTSP811E.IsFracCover Fr.tree I.d pr.σ (fun j => Δ.FFR Fr pr j.1) (fun j => Δ.FoR Fr pr j.1)
          (fun j => N j.1) yP := by
        refine ⟨fun s => hy.1 _, fun s hs s' hs' hc => ?_⟩
        refine hy.2 (s.1.1, s.2) (by have h0 := mem_allSegs.mp hs; rw [mem_allSegs]; exact h0) (s'.1.1, s'.2)
          (by have h0 := mem_allSegs.mp hs'; rw [mem_allSegs]; exact h0) ?_
        obtain ⟨hne, rest⟩ := hc
        exact ⟨fun h => hne (Subtype.ext h), rest⟩
      have h1 := MTSP811E.tau_le hσ.le hcov
      unfold CellDec.tauPR
      refine h1.trans (le_of_eq ?_)
      congr 1
      rw [sum_allSegs]
      exact (Finset.sum_subtype _ (fun j => by simp) (fun j => ∑ p ∈ segsOf (N j), y (j, p))).symm
    refine (Finset.sum_le_sum fun P _ => hP P).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, sum_allSegs]
    congr 1
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Δ.fcell_contractedR Fr pr j⟩) _
  have hne : ((fun y => ∑ s ∈ allSegs N, y s) '' Cov).Nonempty :=
    ⟨_, fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ => by norm_num⟩, rfl⟩
  have h : (∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauPR Fr pr t P) / pr.σ ≤
      sInf ((fun y => ∑ s ∈ allSegs N, y s) '' Cov) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀' hσ]
    exact key y hy
  unfold CellDec.tauAllR MTSP811E.tau
  calc _ = pr.σ * ((∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauPR Fr pr t P) / pr.σ) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hσ.le

theorem lemma_8_11_det_R2 (hσ : 0 < pr.σ) (hlam : 1 ≤ pr.lam)
    (t : Δ.FIdxR Fr pr → Fin n → ℝ)
    (ht : ∀ j, MTSP811E.AdmissibleR Fr.tree I.d (Δ.FFR Fr pr j) (Δ.FoR Fr pr j) pr.lam Co.r (t j))
    (hopt : ∀ j t', MTSP811E.AdmissibleR Fr.tree I.d (Δ.FFR Fr pr j) (Δ.FoR Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase Fr.tree.root, t' x ≤ ∑ x ∈ Finset.univ.erase Fr.tree.root, t j x) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ ≤
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P),
        (Δ.APR Fr pr t P - 2 * Δ.tauPR Fr pr t P) := by
  obtain ⟨hF, ho, hFpar', hFo', hlink⟩ := frag_shapeR Fr pr Δ
  obtain ⟨hUw, hUd⟩ := U_dominated Cm pr hσ
  have h := MTSPR2.lemma_8_11_R2 I.T Fr.tree I.d I.symm d_nonneg pr.σ hσ (Cm.Udisc pr.σ) hUw hUd
    (Δ.FFR Fr pr) (Δ.FoR Fr pr) hF ho hFpar' hFo' hlink (Δ.H pr) (H_up_pf pr Δ) (H_hH1R Fr pr Δ)
    (H_disR Fr pr Δ) (H_hH2R Fr pr Δ) (hHrootR Fr pr Δ) pr.lam Co.r hlam (H_hH3R Cm Fr pr Δ) t ht hopt
  have hW : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) ≤
      ∑ x ∈ (Finset.univ.erase I.T.root) \ Δ.H pr, I.d x (I.T.par x) := by
    rw [← H_weight_pf Cm pr Δ]
    exact Finset.sum_le_sum fun x hx =>
      ws_le_wT Cm x (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hx).1)
  have hD := D_U_le Cm pr hσ
  have hA := A_H_leR Fr pr Δ hσ t ht
  have hA0 : 0 ≤ ∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hlam0 : 0 < pr.lam := by linarith
  have hAl : (∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811E.discretize pr.σ (t j) x : ℝ)) / pr.lam ≤ I.M / pr.lam :=
    div_le_div_of_nonneg_right hA hlam0.le
  have hsA := sum_APR Fr pr Δ t
  have hsT := tau_splitR Fr pr Δ hσ t
  have hn1 : ((n - 1 : ℕ) : ℝ) * pr.σ ≤ n * pr.σ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hσ.le
  have e : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.APR Fr pr t P - 2 * Δ.tauPR Fr pr t P) =
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.APR Fr pr t P -
        2 * ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauPR Fr pr t P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e, hsA]
  simp only [Inst.nr] at hD
  simp only [CellDec.tauAllR] at hsT
  nlinarith

end Contracted

end MTSPS8E

end ASM63


section ASM64
-- from Solutions.S8.R2_Final

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n : ℕ} {I : Inst n} {Co : Core I}

section Contracted2R
variable (Cm : Cmp I Co) (Fr : FragsR2 I Co) (pr : Par)

theorem lemma_8_11_model_R2 {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ)
    (t : ∀ ω, (dec ω).FIdxR Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase Fr.tree.root, t' x ≤ ∑ x ∈ Finset.univ.erase Fr.tree.root, t ω j x) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ -
        3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) ≤
      avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).APR Fr pr (t ω) P - 2 * (dec ω).tauPR Fr pr (t ω) P)) := by
  have hdet : ∀ ω,
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P -
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).GPcon pr Cm P -
        (8 * (I.M - Cm.wTot) + I.M / pr.lam + 9 * n * pr.σ) ≤
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).APR Fr pr (t ω) P - 2 * (dec ω).tauPR Fr pr (t ω) P) := by
    intro ω
    have h := lemma_8_11_det_R2 Cm Fr pr (dec ω) hok.hσ hok.hlam (t ω) (ht ω) (hopt ω)
    rw [Finset.sum_sub_distrib] at h
    linarith
  have ha := avg_mono hdet
  simp only [avg_sub, avg_const] at ha
  have h812 := claim_8_12_pf Cm pr dec hPD hok
  linarith

end Contracted2R

theorem lemma_8_1_R2 (Cm : Cmp I Co) (Fr : FragsR2 I Co) (pr : Par) {δ βbuf κ : ℝ} (hok : ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) (hPD : PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdxR Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase Fr.tree.root, t' x ≤ ∑ x ∈ Finset.univ.erase Fr.tree.root, t ω j x) :
    Cm.wTot - 8 * (I.M - Cm.wTot) - pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        errBudget n I.M (cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      avg (fun ω => (dec ω).LobjR Fr pr (KP ω) (t ω)) := by
  have h83 := lemma_8_3_final Cm pr dec hPD hok KP hKP
  have h811 := lemma_8_11_model_R2 Cm Fr pr dec hPD hok t ht hopt
  have h82 := claim_8_2_final Cm dec hPD hok.hℓ hok.hδ

  have hdet : ∀ ω,
      ∑ P, (dec ω).RP Cm P + (∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f -
        (2 * I.M / pr.Q + βbuf + n * pr.ℓ / pr.na)) ≤
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) +
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P := by
    intro ω
    obtain ⟨hw, hb⟩ := sum_cells Cm (dec ω)
    have h15 := claim_8_15_pf pr hok dec hPD ω
    have hsplitR := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P => (dec ω).Contracted pr P) (fun P => (dec ω).RP Cm P)
    have hsplitW := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P => (dec ω).Contracted pr P) (fun P => (dec ω).wP P - (dec ω).wBP Cm P)
    have hcB : 0 ≤ ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wBP Cm P :=
      Finset.sum_nonneg fun P _ => wBP_nonneg Cm (dec ω) P
    have hw2 : ∑ P, ((dec ω).wP P - (dec ω).wBP Cm P) =
        ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - Cm.wB := by
      rw [Finset.sum_sub_distrib, hw, hb]
    have hcon : ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P) =
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wP P -
          ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wBP Cm P :=
      Finset.sum_sub_distrib _ _
    have hreg : ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) =
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), ((dec ω).wP P - (dec ω).wBP Cm P) +
          ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).RP Cm P :=
      Finset.sum_add_distrib
    rw [hw2, hcon] at hsplitW
    rw [hreg]
    unfold Cmp.wB at hsplitW
    linarith
  have ha := avg_mono hdet
  rw [avg_add, avg_const, avg_add] at ha
  have hL : ∀ ω, (dec ω).LobjR Fr pr (KP ω) (t ω) =
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P +
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
          ((dec ω).APR Fr pr (t ω) P - 2 * (dec ω).tauPR Fr pr (t ω) P) := fun ω => rfl
  simp only [hL]
  rw [avg_add]
  unfold errBudget
  have hr : 0 ≤ Co.r := Co.hr.le
  linarith

theorem lemma_8_1_K_R2 (Cm : Cmp I Co) (Fr : FragsR2 I Co) (pr : Par) {δ βbuf κ : ℝ} (hok : ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) (hPD : PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdxR Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811E.AdmissibleR Fr.tree I.d ((dec ω).FFR Fr pr j) ((dec ω).FoR Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase Fr.tree.root, t' x ≤ ∑ x ∈ Finset.univ.erase Fr.tree.root, t ω j x) :
    I.Kv - 107 * I.D - 18 * Co.θ - pr.Q * cDam Co.r pr.ℓ δ Co.μ * (6 * I.D + Co.θ) - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        errBudget n I.M (cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      avg (fun ω => (dec ω).LobjR Fr pr (KP ω) (t ω)) := by
  have h := lemma_8_1_R2 Cm Fr pr hok dec hPD KP hKP t ht hopt
  have hcD : 0 ≤ cDam Co.r pr.ℓ δ Co.μ := by
    unfold cDam
    have := hok.hμ; have := hok.hℓ; have := hok.hδ; have := Co.hr
    positivity
  have hQ := hok.hQ.le
  have hB : Cm.wB ≤ 6 * I.D + Co.θ := Cm.hB
  have hQB : pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB ≤ pr.Q * cDam Co.r pr.ℓ δ Co.μ * (6 * I.D + Co.θ) :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hQ hcD)
  have hT : I.Kv - 11 * I.D - 2 * Co.θ ≤ Cm.wTot := by
    have h1 := Cm.h1w; have h2 := Cm.hT1S
    rw [Finset.sum_sub_distrib] at h2
    unfold Cmp.wTot; linarith
  have hM : I.M = I.Kv + I.D := by unfold Inst.D; ring
  nlinarith

end MTSPS8E

end ASM64


section ASM65
-- from Solutions.S9v2.N_Bridge

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset MTSPS8E

section Bridge
variable {n : ℕ}

def N_core (I : Inst n) (St : Stage n) (c : ACore n) (hroot : I.T.root ∈ St.S) (hr : 0 < St.r)
    (hnet : ∀ v, ∃ u ∈ St.S ∪ St.N, I.d v u ≤ St.r)
    (hstop : cutLP I.d (St.S ∪ St.N) - cutLP I.d St.S ≤ St.θ) (hl : ACoreLaw I.d St c) : Core I where
  S := St.S
  N := St.N
  hroot := hroot
  r := St.r
  hr := hr
  hnet := hnet
  θ := St.θ
  hstop := hstop
  m := c.m
  C := c.C
  q := c.q
  hq := hl.hq
  hleaf := hl.hleaf
  hCw := hl.hCw
  μ := c.μ
  hmesh := hl.hmesh

variable (I : Inst n) (St : Stage n) (c : ACore n) (hroot : I.T.root ∈ St.S) (hr : 0 < St.r)
    (hnet : ∀ v, ∃ u ∈ St.S ∪ St.N, I.d v u ≤ St.r)
    (hstop : cutLP I.d (St.S ∪ St.N) - cutLP I.d St.S ≤ St.θ) (hl : ACoreLaw I.d St c)

def N_dec (Δ : ACells c) (hΔ : ACellsLaw Δ) : CellDec (N_core I St c hroot hr hnet hstop hl) where
  cells := Δ.cells
  buffer := Δ.buffer
  hbuf := hΔ.hbuf
  hconn := hΔ.hconn
  hedge := hΔ.hedge
  hcellEdge := hΔ.hcellEdge
  cellOf := Δ.cellOf
  hcellOf := fun v => ⟨Δ.hcellOf v, hΔ.hq v⟩
  hint := hΔ.hint

def N_pr : MTSPS8E.Par := ⟨St.ℓ, St.Q, St.lam, St.na, St.σ⟩

def N_fr (rank : Fin n → ℕ) (hR : ∀ r ∈ St.Sroot, St.parR r = r)
    (hrank : ∀ v, v ∉ St.Sroot → rank (St.parR v) < rank v)
    (hsubT : ∀ v, v ∉ St.Sroot → s(v, St.parR v) ∈ I.E) (hbase : St.Sroot ∪ St.Ssplit ⊆ St.S)
    (hrootR : I.T.root ∈ St.Sroot) (htree : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v) :
    FragsR2 I (N_core I St c hroot hr hnet hstop hl) where
  Sroot := St.Sroot
  Ssplit := St.Ssplit
  parR := St.parR
  rank := rank
  hR := hR
  hrank := hrank
  hsubT := hsubT
  hbase := hbase
  hrootR := hrootR
  tree := St.tree
  htree := htree

variable {I St c hroot hr hnet hstop hl}
variable (rank : Fin n → ℕ) (hR : ∀ r ∈ St.Sroot, St.parR r = r)
    (hrank : ∀ v, v ∉ St.Sroot → rank (St.parR v) < rank v)
    (hsubT : ∀ v, v ∉ St.Sroot → s(v, St.parR v) ∈ I.E) (hbase : St.Sroot ∪ St.Ssplit ⊆ St.S)
    (hrootR : I.T.root ∈ St.Sroot) (htree : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v)

lemma N_Lobj_eq (Δ : ACells c) (hΔ : ACellsLaw Δ) (KP : Δ.Idx → ℝ) (t : Δ.FIdx I.d St → Fin n → ℝ) :
    Δ.Lreg I.d St KP + Δ.Atot I.d St t - 2 * Δ.tauTot I.d St t =
      (N_dec I St c hroot hr hnet hstop hl Δ hΔ).LobjR
        (N_fr I St c hroot hr hnet hstop hl rank hR hrank hsubT hbase hrootR htree) (N_pr St) KP t := by
  unfold CellDec.LobjR ACells.Lreg ACells.Atot ACells.tauTot
  rw [Finset.sum_sub_distrib, Finset.mul_sum, add_sub_assoc]
  rfl

lemma N_pd {Ω : Type*} [Fintype Ω] (cells : Ω → ACells c) (hΔ : ∀ ω, ACellsLaw (cells ω)) {ℓ δ βbuf κ : ℝ}
    (h : PortDensityA I.d St.S c cells ℓ δ βbuf κ) :
    PortDensity (N_core I St c hroot hr hnet hstop hl)
      (fun ω => N_dec I St c hroot hr hnet hstop hl (cells ω) (hΔ ω)) ℓ δ βbuf κ :=
  ⟨h.pd_path, h.pd_ball, h.int_len, h.buf_len, h.int_count⟩

include rank hR hrank hsubT hbase hrootR htree in

theorem N_assemble {P : Par} (im : Impl P I.d) (hl : ACoreLaw I.d St (im.core St))
    (hroot : I.T.root ∈ St.S) (hr : 0 < St.r) (hnet : ∀ v, ∃ u ∈ St.S ∪ St.N, I.d v u ≤ St.r)
    (hstop : cutLP I.d (St.S ∪ St.N) - cutLP I.d St.S ≤ St.θ)
    (hcl : ∀ ωc, ACellsLaw (im.cells St ωc)) {δ βbuf κ : ℝ}
    (hpd : PortDensityA I.d St.S (im.core St) (im.cells St) St.ℓ δ βbuf κ)
    (hKPb : ∀ ωc (Q : (im.cells St ωc).Idx), ¬ (im.cells St ωc).Contracted I.d St Q →
      ∀ (k : ℕ) (t : WeightedTree (Fin k)) ev ep, (im.cells St ωc).Feasible I.d Q t ev ep →
        ∑ e ∈ t.G.edgeFinset, t.w e ≤ im.KP St ωc Q)
    (hadm : ∀ ωc j, MTSP811E.AdmissibleR St.tree I.d ((im.cells St ωc).FF I.d St j)
      ((im.cells St ωc).Fo I.d St j) St.lam St.r (im.short St ωc j))
    (hopt : ∀ ωc j t', MTSP811E.AdmissibleR St.tree I.d ((im.cells St ωc).FF I.d St j)
      ((im.cells St ωc).Fo I.d St j) St.lam St.r t' →
      ∑ x ∈ univ.erase St.tree.root, t' x ≤ ∑ x ∈ univ.erase St.tree.root, im.short St ωc j x)
    (hℓ : 0 < St.ℓ) (hQ : 0 < St.Q) (hlam : 1 ≤ St.lam) (hna : 0 < St.na) (hnan : St.na ≤ n)
    (hσ : 0 < St.σ) (hδ : 0 ≤ δ) (h12 : 12 * St.r < St.ℓ) (h2lam : 2 * St.lam * St.r < St.ℓ)
    (hμ : (im.core St).μ < 3 * St.r) :
    I.Kv - 107 * I.D - 18 * St.θ - St.Q * cDam St.r St.ℓ δ (im.core St).μ * (6 * I.D + St.θ) -
        2 * I.M / St.Q - I.M / St.lam - 9 * n * St.σ -
        errBudget n I.M (cutLP I.d St.S) St.r St.ℓ St.lam St.na δ βbuf κ ≤
      MTSPS8E.avg (fun ωc => im.Lobj St ωc) := by
  let Co := N_core I St (im.core St) hroot hr hnet hstop hl
  obtain ⟨Cm⟩ := exists_cmp I Co
  let Fr := N_fr I St (im.core St) hroot hr hnet hstop hl rank hR hrank hsubT hbase hrootR htree
  let dec : ΩC P n → CellDec Co := fun ωc => N_dec I St (im.core St) hroot hr hnet hstop hl (im.cells St ωc) (hcl ωc)
  have hok : ParOK Co (N_pr St) δ := ⟨hℓ, hQ, hlam, hna, hnan, hσ, hδ, h12, h2lam, hμ⟩
  have hPD : PortDensity Co dec St.ℓ δ βbuf κ := N_pd (cells := im.cells St) hcl hpd
  have h := lemma_8_1_K_R2 (pr := N_pr St) Cm Fr hok dec hPD (fun ωc => im.KP St ωc)
    (fun ωc Q hQ => hKPb ωc Q hQ) (fun ωc => im.short St ωc) (fun ωc j => hadm ωc j)
    (fun ωc j t' ht' => hopt ωc j t' ht')
  have heq : (fun ωc => (dec ωc).LobjR Fr (N_pr St) (im.KP St ωc) (im.short St ωc)) =
      fun ωc => im.Lobj St ωc := by
    funext ωc
    exact (N_Lobj_eq rank hR hrank hsubT hbase hrootR htree (im.cells St ωc) (hcl ωc) _ _).symm
  rw [heq] at h
  exact h

end Bridge

end MTSPS9E

end ASM65


section ASM66
-- from Solutions.S9v2.N_Inst

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma N_KR_mono {R : Finset (Fin n)} {z : Fin n} (hz : z ∈ R) :
    RootedKruskalE.kruskalRooted d R ⊆ RootedKruskalE.kruskalRooted d {z} := by
  intro e he
  unfold RootedKruskalE.kruskalRooted at he ⊢
  rw [Finset.mem_filter] at he ⊢
  refine ⟨Finset.mem_univ _, he.2.1, fun a b hab hc => he.2.2 a b hab ?_⟩
  unfold RootedKruskalE.conn at hc ⊢
  refine hc.mono ?_
  unfold RootedKruskalE.gr
  intro x y hxy
  rw [fromEdgeSet_adj] at hxy ⊢
  refine ⟨?_, hxy.2⟩
  rcases Finset.mem_union.mp hxy.1 with h | h
  · exact Finset.mem_union_left _ h
  · refine Finset.mem_union_right _ ?_
    have hs : ({z} : Finset (Fin n)).sym2 ⊆ R.sym2 := Finset.sym2_mono (Finset.singleton_subset_iff.mpr hz)
    exact hs h

lemma N_tree_reach (T : MTSP814E.RTree (Fin n)) (v : Fin n) :
    (MTSPPK.gr (MTSP811E.edges T)).Reachable v T.root := by
  obtain ⟨k, hk⟩ := T.reach v
  induction k generalizing v with
  | zero => simp at hk; rw [hk]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have h1 := ih (T.par v) hk
    by_cases hv : v = T.root
    · rw [hv]
    · refine SimpleGraph.Reachable.trans ?_ h1
      apply SimpleGraph.Adj.reachable
      unfold MTSPPK.gr
      rw [fromEdgeSet_adj]
      exact ⟨MTSP811E.edgeOf_mem hv, (MTSP811E.par_ne_self hv).symm⟩

theorem N_exists_inst {R : Finset (Fin n)} {z : Fin n} (hz : z ∈ R) :
    ∃ (E : Finset (Sym2 (Fin n))) (T : MTSP814E.RTree (Fin n)), DoublingMST.IsMSTOf d univ E ∧
      MTSP811E.edges T = E ∧ T.root = z ∧ RootedKruskalE.kruskalRooted d R ⊆ E := by
  have hMSF := I_KR_published_MSF (d := d) (R := {z}) (Finset.singleton_nonempty z)
  set E := RootedKruskalE.kruskalRooted d {z} with hEdef
  have hspan : (DoublingMST.completeGraph n).IsSpanningTree E := by
    have hK := hMSF.1
    refine ⟨fun u v => ?_, hK.1⟩
    obtain ⟨r1, ⟨hr1, hu⟩, -⟩ := hK.2 u
    obtain ⟨r2, ⟨hr2, hv⟩, -⟩ := hK.2 v
    rw [Finset.mem_singleton] at hr1 hr2
    subst hr1 hr2
    have := (MTSPPK.reachIn_iff.mp hu).trans (MTSPPK.reachIn_iff.mp hv).symm
    exact MTSPPK.reachIn_iff.mpr this
  have hMST : DoublingMST.IsMSTOf d univ E :=
    ⟨hspan, Finset.subset_univ _, fun T' hT' _ => hMSF.2 T' (I_spanning_rooted hT' z)⟩
  set T := ftree {z} (parR d {z}) z with hTdef
  obtain ⟨hTroot, hTpar, -⟩ := I_ftree_spec (d := d) {z} z (Finset.mem_singleton_self z)
  have hspec := (I_parR_spec (d := d) {z} (Finset.singleton_nonempty z)).2
  have hsub : MTSP811E.edges T ⊆ E := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := MTSP811E.mem_edges.mp he
    have hxz : x ∉ ({z} : Finset (Fin n)) := by
      rw [Finset.mem_singleton]; rw [← hTroot]; exact hx
    unfold MTSP811E.edgeOf
    rw [hTpar x hxz]
    exact (hspec x hxz).1
  have hEq : MTSP811E.edges T = E := by
    refine Finset.Subset.antisymm hsub fun e he => ?_
    by_contra heT
    induction e with
    | _ a b =>
    have hs : MTSP811E.edges T ⊆ E.erase s(a, b) := fun f hf =>
      Finset.mem_erase.mpr ⟨fun h => heT (h ▸ hf), hsub hf⟩
    rcases MTSPPK.rootless_or hMSF.1 he with h | h
    · refine h z (Finset.mem_singleton_self z) ?_
      have := N_tree_reach T a
      rw [hTroot] at this
      exact this.mono (MTSPPK.gr_mono hs)
    · refine h z (Finset.mem_singleton_self z) ?_
      have := N_tree_reach T b
      rw [hTroot] at this
      exact this.mono (MTSPPK.gr_mono hs)
  exact ⟨E, T, hMST, hEq, hTroot, N_KR_mono hz⟩

section Net
variable (S : Finset (Fin n)) (r : ℝ)

noncomputable def N_step (N : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  if ∀ u ∈ S ∪ N, r < d v u then insert v N else N

lemma N_fold_sub : ∀ (l : List (Fin n)) (N0 : Finset (Fin n)), N0 ⊆ l.foldl (N_step (d := d) S r) N0 := by
  intro l
  induction l with
  | nil => intro N0; exact subset_rfl
  | cons x l ih =>
    intro N0
    refine subset_trans ?_ (ih _)
    unfold N_step
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl

lemma N_fold_cover (hd : DoublingMST.IsMetric d) (hr : 0 ≤ r) :
    ∀ (l : List (Fin n)) (N0 : Finset (Fin n)), ∀ v ∈ l,
      ∃ u ∈ S ∪ l.foldl (N_step (d := d) S r) N0, d v u ≤ r := by
  intro l
  induction l with
  | nil => intro N0 v hv; simp at hv
  | cons x l ih =>
    intro N0 v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hsub := N_fold_sub (d := d) S r l (N_step (d := d) S r N0 v)
      simp only [List.foldl_cons]
      by_cases hc : ∀ u ∈ S ∪ N0, r < d v u
      · refine ⟨v, Finset.mem_union_right _ (hsub ?_), by rw [(hd.1 v v).2 rfl]; exact hr⟩
        unfold N_step; rw [if_pos hc]; exact Finset.mem_insert_self _ _
      · push Not at hc
        obtain ⟨u, hu, hle⟩ := hc
        refine ⟨u, ?_, hle⟩
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ h
        · refine Finset.mem_union_right _ (hsub ?_)
          unfold N_step; split_ifs
          · exact Finset.mem_insert_of_mem h
          · exact h
    · exact ih _ v hv

lemma N_fold_sep (hd : DoublingMST.IsMetric d) :
    ∀ (l : List (Fin n)) (N0 : Finset (Fin n)), (∀ a ∈ N0, ∀ b ∈ N0, a ≠ b → r < d a b) →
      ∀ a ∈ l.foldl (N_step (d := d) S r) N0, ∀ b ∈ l.foldl (N_step (d := d) S r) N0, a ≠ b → r < d a b := by
  intro l
  induction l with
  | nil => intro N0 h; exact h
  | cons x l ih =>
    intro N0 h
    refine ih _ ?_
    unfold N_step
    split_ifs with hc
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · subst ha'; exact hc b (Finset.mem_union_right _ hb')
      · subst hb'; rw [hd.2.1]; exact hc a (Finset.mem_union_right _ ha')
      · exact h a ha' b hb' hab
    · exact h

lemma N_net_cover (hd : DoublingMST.IsMetric d) (hr : 0 ≤ r) (v : Fin n) :
    ∃ u ∈ S ∪ greedyNet d S r, d v u ≤ r :=
  N_fold_cover S r hd hr (List.finRange n) ∅ v (List.mem_finRange v)

lemma N_net_sep (hd : DoublingMST.IsMetric d) :
    ∀ a ∈ greedyNet d S r, ∀ b ∈ greedyNet d S r, a ≠ b → r < d a b :=
  N_fold_sep S r hd (List.finRange n) ∅ (by simp)

lemma N_net_card (hd : DoublingMST.IsMetric d) (hr : 0 < r) :
    ((greedyNet d S r).card : ℝ) ≤ 1 + 2 * DoublingMST.mstWeight d / r := by
  have hM := I_mst_nonneg hd
  by_cases h2 : 2 ≤ (greedyNet d S r).card
  · have h := net_size_bound d hd (greedyNet d S r) r hr.le h2
      (fun a ha b hb hab => (N_net_sep S r hd a ha b hb hab).le)
    have : ((greedyNet d S r).card : ℝ) ≤ 2 * DoublingMST.mstWeight d / r := by
      rw [le_div_iff₀ hr]; exact h
    linarith
  · push Not at h2
    have : ((greedyNet d S r).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (greedyNet d S r).card ≤ 1)
    have : 0 ≤ 2 * DoublingMST.mstWeight d / r := by positivity
    linarith

end Net

section Loop
variable (P : Par) (Mhat : ℝ)

theorem N_loop_fin (g : ℕ → ℝ) (hg : ∀ (T : Finset (Fin n)) j, ((greedyNet d T (radius P Mhat n j)).card : ℝ) ≤ g j) :
    ∀ (f : ℕ) (S : Finset (Fin n)) (k : ℕ) (S' N : Finset (Fin n)) (k' : ℕ),
      loop P d Mhat f S k = .fin S' N k' →
      S ⊆ S' ∧ k ≤ k' ∧ k' < k + f ∧ N = greedyNet d S' (radius P Mhat n k') ∧
        cutLP d (S' ∪ N) - cutLP d S' < P.ε * Mhat ∧
        (S'.card : ℝ) ≤ S.card + ∑ j ∈ Finset.Ico k k', g j := by
  intro f
  induction f with
  | zero => intro S k S' N k' h; simp [loop] at h
  | succ f ih =>
    intro S k S' N k' h
    simp only [loop] at h
    split_ifs at h with h1 h2
    · obtain ⟨hS, hk, hkf, hN, hstop, hcard⟩ := ih _ _ _ _ _ h
      refine ⟨Finset.subset_union_left.trans hS, by omega, by omega, hN, hstop, ?_⟩
      have hU : ((S ∪ greedyNet d S (radius P Mhat n k)).card : ℝ) ≤ S.card + g k := by
        have := Finset.card_union_le S (greedyNet d S (radius P Mhat n k))
        have h' : ((S ∪ greedyNet d S (radius P Mhat n k)).card : ℝ) ≤
            S.card + (greedyNet d S (radius P Mhat n k)).card := by exact_mod_cast this
        linarith [hg S k]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k')]
      linarith
    · cases h
      refine ⟨subset_rfl, le_rfl, by omega, rfl, by push Not at h2; linarith, by simp⟩

theorem N_outcome_run {ωb : ΩB P n} {St : Stage n} (hSt : outcome P d Mhat ωb = .run St) :
    ∃ hR : (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1)).Nonempty,
      loop P d Mhat P.fuel (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n) 0 =
        .fin St.S St.N St.k ∧
      St.r = radius P Mhat n St.k ∧ St.θ = P.ε * Mhat ∧
      St.ℓ = Mhat / n * npow n (expo P St.k / 2) ∧ St.σ = P.ε * Mhat / (100 * n) ∧
      St.na = npow n (expo P St.k) ∧ St.lam = P.lam ∧ St.Q = P.Q ∧
      St.Sroot = Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∧ St.Ssplit = ptsOf ωb.2.2 ∧
      St.parR = parR d St.Sroot ∧
      St.tree = ftree St.Sroot (parR d St.Sroot) ((Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1)).min' hR) := by
  simp only [outcome] at hSt
  split_ifs at hSt with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at hSt
  cases l with
  | early w => cases hSt
  | fail => cases hSt
  | fin S N k => cases hSt; exact ⟨hR.1, by first | exact hl | rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Loop

end MTSPS9E

end ASM66


section ASM67
-- from Solutions.S9v2.N_Num

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset MTSPS8E

lemma N_npow_le (n : ℕ) (x : ℝ) : (2 : ℝ) ^ (x * (Nat.clog 2 n : ℝ)) ≤ npow n x := by
  unfold npow
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)

lemma N_le_npow (n : ℕ) (x : ℝ) : npow n x ≤ 2 * (2 : ℝ) ^ (x * (Nat.clog 2 n : ℝ)) := by
  unfold npow
  rw [← Real.rpow_intCast]
  calc (2 : ℝ) ^ ((⌈x * (Nat.clog 2 n : ℝ)⌉ : ℤ) : ℝ) ≤ (2 : ℝ) ^ (x * (Nat.clog 2 n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.ceil_lt_add_one _).le
    _ = 2 * (2 : ℝ) ^ (x * (Nat.clog 2 n : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

lemma N_rpow_pow (y : ℝ) (k : ℕ) : ((2 : ℝ) ^ y) ^ k = (2 : ℝ) ^ (y * k) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem N_budget (n : ℕ) (hn : 1 ≤ n) (Mh M KS s Λ lam e A B C G : ℝ) (he : 1 ≤ e) (hA1 : e ≤ A)
    (hA2 : A ≤ 2 * e) (hB1 : e ^ 5 ≤ B) (hB2 : B ≤ 2 * e ^ 5) (hC : e ^ 10 ≤ C) (hMh : 0 < Mh)
    (hM : M ≤ Mh) (hK : KS ≤ Mh) (hs0 : 0 ≤ s) (hs : s ≤ n * Λ / e ^ 10) (hG : (n : ℝ) ^ 2 ≤ G)
    (hlam : 0 ≤ lam) :
    errBudget n M KS (Mh / n * A) (Mh / n * B) lam C (6 * s / G) (8 * (Mh / n * B) * s) (4 * s) ≤
      Mh * (176 + 72 * lam + 172 * Λ) / e ^ 3 := by
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast hn
  have hX0 : 0 < X := by linarith
  have he0 : 0 < e := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  set q1 := A / B
  set q2 := A ^ 2 / B
  set q3 := A * s / G
  set q4 := A * s / X
  set q5 := B * s / X
  set q6 := B / C
  have key : errBudget n M KS (Mh / X * A) (Mh / X * B) lam C (6 * s / G) (8 * (Mh / X * B) * s) (4 * s) =
      3 * M * q1 + 30 * Mh * q3 + 36 * Mh * q2 + 18 * lam * Mh * q2 + 12 * KS * q1 + 48 * Mh * q4 +
        8 * Mh * q5 + Mh * q6 := by
    unfold errBudget
    simp only [q1, q2, q3, q4, q5, q6]
    rw [← hX]
    field_simp
    ring
  rw [key]
  set u := 1 / e ^ 3 with hu
  have hu0 : 0 < u := by positivity
  have e3 : 0 < e ^ 3 := by positivity
  have hΛ : 0 ≤ Λ := by
    have h10 : 0 < e ^ 10 := by positivity
    have h1 : 0 ≤ X * Λ / e ^ 10 := hs0.trans hs
    have h2 : 0 ≤ X * Λ := by
      have := mul_nonneg h1 h10.le
      rwa [div_mul_cancel₀ _ (ne_of_gt h10)] at this
    exact (mul_nonneg_iff_of_pos_left hX0).mp h2

  have e34 : e ^ 3 ≤ e ^ 4 := pow_le_pow_right₀ he (by norm_num)
  have e35 : e ^ 3 ≤ e ^ 5 := pow_le_pow_right₀ he (by norm_num)
  have hq1 : q1 ≤ 2 * u := by
    simp only [q1, hu]
    rw [div_le_iff₀ hB0]
    have h1 : 2 * (1 / e ^ 3) * B ≥ 2 * (1 / e ^ 3) * e ^ 5 := by gcongr
    have h2 : 2 * (1 / e ^ 3) * e ^ 5 = 2 * e ^ 2 := by field_simp
    have h3 : e ≤ e ^ 2 := by nlinarith
    linarith
  have hq2 : q2 ≤ 4 * u := by
    simp only [q2, hu]
    rw [div_le_iff₀ hB0]
    have h1 : 4 * (1 / e ^ 3) * B ≥ 4 * (1 / e ^ 3) * e ^ 5 := by gcongr
    have h2 : 4 * (1 / e ^ 3) * e ^ 5 = 4 * e ^ 2 := by field_simp
    have h3 : A ^ 2 ≤ (2 * e) ^ 2 := pow_le_pow_left₀ hA0.le hA2 2
    have h4 : (2 * e) ^ 2 = 4 * e ^ 2 := by ring
    linarith
  have hsX : s / X ≤ Λ / e ^ 10 := by
    rw [div_le_iff₀ hX0]
    calc s ≤ X * Λ / e ^ 10 := hs
      _ = Λ / e ^ 10 * X := by ring
  have hq4 : q4 ≤ 2 * Λ * u := by
    have : q4 = A * (s / X) := by simp only [q4]; ring
    rw [this]
    calc A * (s / X) ≤ (2 * e) * (Λ / e ^ 10) :=
          mul_le_mul hA2 hsX (div_nonneg hs0 hX0.le) (by linarith)
      _ = 2 * Λ * (1 / e ^ 3) * (1 / e ^ 6) := by field_simp
      _ ≤ 2 * Λ * (1 / e ^ 3) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact one_le_pow₀ he
      _ = 2 * Λ * u := by rw [hu]; ring
  have hq5 : q5 ≤ 2 * Λ * u := by
    have : q5 = B * (s / X) := by simp only [q5]; ring
    rw [this]
    calc B * (s / X) ≤ (2 * e ^ 5) * (Λ / e ^ 10) :=
          mul_le_mul hB2 hsX (div_nonneg hs0 hX0.le) (by positivity)
      _ = 2 * Λ * (1 / e ^ 3) * (1 / e ^ 2) := by field_simp
      _ ≤ 2 * Λ * (1 / e ^ 3) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact one_le_pow₀ he
      _ = 2 * Λ * u := by rw [hu]; ring
  have hq3 : q3 ≤ 2 * Λ * u := by
    have hsG : s / G ≤ s / X := by
      apply div_le_div_of_nonneg_left hs0 hX0
      calc X ≤ X ^ 2 := by nlinarith
        _ ≤ G := hG
    have : q3 = A * (s / G) := by simp only [q3]; ring
    rw [this]
    calc A * (s / G) ≤ A * (s / X) := mul_le_mul_of_nonneg_left hsG hA0.le
      _ = q4 := by simp only [q4]; ring
      _ ≤ _ := hq4
  have hq6 : q6 ≤ 2 * u := by
    simp only [q6, hu]
    rw [div_le_iff₀ hC0]
    have h1 : 2 * (1 / e ^ 3) * C ≥ 2 * (1 / e ^ 3) * e ^ 10 := by gcongr
    have h2 : 2 * (1 / e ^ 3) * e ^ 10 = 2 * e ^ 7 := by field_simp
    have h3 : e ^ 5 ≤ e ^ 7 := pow_le_pow_right₀ he (by norm_num)
    linarith
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hMq : 3 * M * q1 + 12 * KS * q1 ≤ 15 * Mh * q1 := by
    have a1 : M * q1 ≤ Mh * q1 := mul_le_mul_of_nonneg_right hM hq10
    have a2 : KS * q1 ≤ Mh * q1 := mul_le_mul_of_nonneg_right hK hq10
    linarith
  have hgoal : Mh * (176 + 72 * lam + 172 * Λ) / e ^ 3 = Mh * u * (176 + 72 * lam + 172 * Λ) := by
    rw [hu]; ring
  rw [hgoal]
  have t1 : 15 * Mh * q1 ≤ 15 * Mh * (2 * u) := by gcongr
  have t2 : 30 * Mh * q3 ≤ 30 * Mh * (2 * Λ * u) := by gcongr
  have t3 : 36 * Mh * q2 ≤ 36 * Mh * (4 * u) := by gcongr
  have t4 : 18 * lam * Mh * q2 ≤ 18 * lam * Mh * (4 * u) := by gcongr
  have t5 : 48 * Mh * q4 ≤ 48 * Mh * (2 * Λ * u) := by gcongr
  have t6 : 8 * Mh * q5 ≤ 8 * Mh * (2 * Λ * u) := by gcongr
  have t7 : Mh * q6 ≤ Mh * (2 * u) := by gcongr
  linarith

lemma N_nat_grow : ∀ m : ℕ, 32 ≤ m → 240000 * (m + 1) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

lemma N_grow {y : ℝ} (hy : 128 ≤ y) : 60000 * y ≤ (2 : ℝ) ^ (y / 4) := by
  set m := ⌊y / 4⌋₊ with hm
  have hy0 : 0 ≤ y / 4 := by linarith
  have hm1 : (m : ℝ) ≤ y / 4 := Nat.floor_le hy0
  have hm2 : y / 4 < m + 1 := Nat.lt_floor_add_one _
  have hm32 : 32 ≤ m := by
    rw [hm]; exact Nat.le_floor (by norm_num; linarith)
  have h1 : ((240000 * (m + 1) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast N_nat_grow m hm32
  push_cast at h1
  have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (y / 4) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1
  nlinarith

theorem N_large {ε a' a : ℝ} {n : ℕ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha' : 0 < a')
    (ha'6 : a' ≤ 1 / 10 ^ 6) (haa : a' ≤ a) (hn : (1 / (ε * a')) ^ (1000 / a') ≤ (n : ℝ)) (hn2 : 2 ≤ n) :
    (176 + 72 * 400 + 172 * (256 * (lg n : ℝ) + 3 * ((⌈1 / ε⌉₊ + 2 : ℕ) : ℝ) + 2)) /
        ((2 : ℝ) ^ (a * (Nat.clog 2 n : ℝ) / 10)) ^ 3 ≤ 91 / 100 * ε := by
  set L : ℝ := (Nat.clog 2 n : ℝ) with hL
  set X : ℝ := 1 / (ε * a') with hXdef
  have hεa : ε * a' ≤ 1 / 10 ^ 13 := by
    calc ε * a' ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha'6 ha'.le (by positivity)
      _ = 1 / 10 ^ 13 := by norm_num
  have hX13 : (10 : ℝ) ^ 13 ≤ X := by
    rw [hXdef, le_div_iff₀ (by positivity)]
    calc (10 : ℝ) ^ 13 * (ε * a') ≤ 10 ^ 13 * (1 / 10 ^ 13) := mul_le_mul_of_nonneg_left hεa (by positivity)
      _ = 1 := by norm_num
  have hX1 : 1 ≤ X := le_trans (by norm_num) hX13
  have hX0 : 0 < X := by linarith
  have hεX : 1 ≤ ε * X := by
    rw [hXdef]
    have : ε * (1 / (ε * a')) = 1 / a' := by field_simp
    rw [this, le_div_iff₀ ha']; linarith
  have haX : 1 / a' ≤ X := by
    rw [hXdef]
    apply one_div_le_one_div_of_le (by positivity)
    have : ε ≤ 1 := hε7.trans (by norm_num)
    nlinarith
  have hεinv : 1 / ε ≤ X := by
    rw [hXdef]
    apply one_div_le_one_div_of_le (by positivity)
    have : a' ≤ 1 := ha'6.trans (by norm_num)
    nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL]; exact_mod_cast Nat.clog_pos one_lt_two (by omega : 1 < n)
  have hL0 : 0 ≤ L := by linarith
  have h2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    rw [hL, Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog one_lt_two n

  have hpow : X ^ (1000 : ℝ) ≤ (2 : ℝ) ^ (a' * L) := by
    have e1 : X ^ (1000 : ℝ) = (X ^ (1000 / a')) ^ a' := by
      rw [← Real.rpow_mul hX0.le]; congr 1; field_simp
    rw [e1, mul_comm a' L, Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (hn.trans h2L) ha'.le
  set y := a * L with hy
  have hay : a' * L ≤ y := mul_le_mul_of_nonneg_right haa hL0
  have hXy : X ^ (1000 : ℝ) ≤ (2 : ℝ) ^ y :=
    hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hay)
  have hy128 : 128 ≤ y := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ y < (2 : ℝ) ^ (128 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
    have h2 : X ^ (10 : ℝ) ≤ X ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h3 : ((10 : ℝ) ^ 13) ^ 10 ≤ X ^ 10 := pow_le_pow_left₀ (by positivity) hX13 10
    have h4 : (2 : ℝ) ^ (128 : ℝ) ≤ ((10 : ℝ) ^ 13) ^ 10 := by
      rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    linarith
  have hy1 : 1 ≤ y := by linarith
  have hX2 : X ^ 2 ≤ (2 : ℝ) ^ (y / 500) := by
    have e1 : X ^ 2 = (X ^ (1000 : ℝ)) ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_mul hX0.le, ← Real.rpow_natCast]; norm_num
    have e2 : (2 : ℝ) ^ (y / 500) = ((2 : ℝ) ^ y) ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; ring_nf
    rw [e1, e2]
    exact Real.rpow_le_rpow (by positivity) hXy (by norm_num)
  have hgrow := N_grow hy128
  have he3 : ((2 : ℝ) ^ (a * L / 10)) ^ 3 ≥ 60000 * y * X ^ 2 := by
    have e1 : ((2 : ℝ) ^ (a * L / 10)) ^ 3 =
        (2 : ℝ) ^ (y / 500) * (2 : ℝ) ^ (y / 4) * (2 : ℝ) ^ (y * (6 / 125)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), N_rpow_pow]
      congr 1; rw [hy]; push_cast; ring
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (y * (6 / 125)) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [e1]
    have h0 : 0 ≤ (2 : ℝ) ^ (y / 500) * (2 : ℝ) ^ (y / 4) := by positivity
    have h2 : X ^ 2 * (60000 * y) ≤ (2 : ℝ) ^ (y / 500) * (2 : ℝ) ^ (y / 4) :=
      mul_le_mul hX2 hgrow (by positivity) (by positivity)
    nlinarith

  have hlg : (lg n : ℝ) ≤ L + 1 := by
    have h : lg n ≤ Nat.clog 2 n + 1 := by
      unfold lg
      rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
      have := Nat.le_pow_clog one_lt_two n
      omega
    rw [hL]; exact_mod_cast h
  have hfuel : ((⌈1 / ε⌉₊ + 2 : ℕ) : ℝ) ≤ 1 / ε + 3 := by
    push_cast
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ε)
    linarith
  have hLy : L ≤ X * y := by
    have h1 : L = (a' * L) * (1 / a') := by field_simp
    rw [h1]
    calc (a' * L) * (1 / a') ≤ y * X := mul_le_mul hay haX (by positivity) (by linarith)
      _ = X * y := by ring
  have hXy1 : X ≤ X * y := le_mul_of_one_le_right hX0.le hy1

  set Q : ℝ := (ε * X) * (X * y) with hQ
  have hXy0 : 0 ≤ X * y := by positivity
  have hQX : X ≤ Q := by
    calc X ≤ X * y := hXy1
      _ = 1 * (X * y) := by ring
      _ ≤ (ε * X) * (X * y) := mul_le_mul_of_nonneg_right hεX hXy0
  have hQ13 : (10 : ℝ) ^ 13 ≤ Q := hX13.trans hQX
  have hLe : L ≤ (ε * X) * y := by
    have h1 : L = (a' * L) * (1 / a') := by field_simp
    have h2 : 1 / a' = ε * X := by rw [hXdef]; field_simp
    rw [h1, h2]
    calc (a' * L) * (ε * X) ≤ y * (ε * X) := mul_le_mul_of_nonneg_right hay (by positivity)
      _ = (ε * X) * y := by ring
  have hLQ : (10 : ℝ) ^ 13 * L ≤ Q := by
    have h0 : 0 ≤ (ε * X) * y := by positivity
    calc (10 : ℝ) ^ 13 * L ≤ X * ((ε * X) * y) := mul_le_mul hX13 hLe (by linarith) hX0.le
      _ = Q := by rw [hQ]; ring
  have hnum : 176 + 72 * 400 + 172 * (256 * (lg n : ℝ) + 3 * ((⌈1 / ε⌉₊ + 2 : ℕ) : ℝ) + 2) ≤ 53056 * Q := by
    nlinarith
  have he0 : 0 < ((2 : ℝ) ^ (a * L / 10)) ^ 3 := by positivity
  rw [div_le_iff₀ he0]
  have : 53056 * Q ≤ 91 / 100 * ε * (60000 * y * X ^ 2) := by
    have : 91 / 100 * ε * (60000 * y * X ^ 2) = 54600 * Q := by rw [hQ]; ring
    rw [this]
    have : 0 ≤ Q := by positivity
    linarith
  have h2 : 91 / 100 * ε * (60000 * y * X ^ 2) ≤ 91 / 100 * ε * ((2 : ℝ) ^ (a * L / 10)) ^ 3 :=
    mul_le_mul_of_nonneg_left he3 (by positivity)
  linarith

end MTSPS9E

end ASM67


section ASM68
-- from Solutions.S9v2.N_Main

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset MTSPS8E

variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma N_cDam_le (r ℓ δ μ : ℝ) (hr : 0 < r) (hℓ : 0 < ℓ) (hμ : μ ≤ r / 100) (hδℓ : δ * ℓ ≤ r) :
    cDam r ℓ δ μ ≤ 13 := by
  unfold cDam
  have hden : 0 < 3 * r - μ := by linarith
  rw [div_le_iff₀ hden]
  have e : (36 * r / ℓ + δ) * ℓ = 36 * r + δ * ℓ := by field_simp
  rw [e]
  linarith

lemma N_pow_clog_le (hn : 2 ≤ n) : (2 : ℝ) ^ (Nat.clog 2 n) ≤ 2 * n := by
  have h1 := Nat.pow_pred_clog_lt_self one_lt_two (by omega : 1 < n)
  have h2 : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [Nat.pred_eq_sub_one] at h1
  have : 2 ^ Nat.clog 2 n ≤ 2 * n := by omega
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
theorem lemma_8_1_alg_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hM2 : Mhat ≤ (1 + c * P.ε) * DoublingMST.mstWeight d)
    (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb)
    (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) :
    cutLP d univ - errAlg P d Mhat ≤ MTSPS8E.avg (fun ωc => im.Lobj St ωc) := by

  obtain ⟨a', ha', haM, hPa⟩ := hP.hstd
  have hε := hP.hε
  have hε7 := hP.hε7
  have hfuel : P.fuel = ⌈1 / P.ε⌉₊ + 2 := by rw [hPa]; rfl
  have ha0 : P.a0 = a' * 10 ^ P.fuel := by rw [hPa]; rfl
  have hn0 : P.n0 = ⌈(1 / (P.ε * a')) ^ (1000 / a')⌉₊ := by rw [hPa]; rfl
  have hgn : P.g n = 2 * lg n := by rw [hPa]; rfl
  have hnbig : 2 ^ 20 ≤ n := I_n_big hε hε7 ha' haM (by rw [← hPa]; exact hn)
  have hn2 : 2 ≤ n := le_trans (by norm_num) hnbig
  have hnR : (2 : ℝ) ^ 20 ≤ n := by exact_mod_cast hnbig
  have hn288 : (288 : ℝ) ≤ n := le_trans (by norm_num) hnR
  have hnpos : (0 : ℝ) < n := by linarith
  have hnreal : (1 / (P.ε * a')) ^ (1000 / a') ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by rw [← hn0]; exact_mod_cast hn)
  have ha6 : a' ≤ 1 / 10 ^ 6 := haM.trans (I_amax_le _)

  have hM0 : 0 ≤ DoublingMST.mstWeight d := I_mst_nonneg hd
  have hKpos : 0 < cutLP d univ := G_cutLP_pos hd hn2
  have hKM : cutLP d univ ≤ DoublingMST.mstWeight d := K_le_M_pf hd
  have hMh0 : 0 < Mhat := by linarith

  obtain ⟨hR, hloop, hr, hθ, hℓ, hσ, hna, hlamS, hQS, hSr, hSs, hpar, htr⟩ := N_outcome_run P Mhat hSt
  have hrad : ∀ j, 0 < radius P Mhat n j := fun j => by
    unfold radius; exact mul_pos (div_pos hMh0 hnpos) (I_npow_pos _)
  obtain ⟨hsub, -, hkf, hN, hstop, hcardS⟩ := N_loop_fin P Mhat
    (fun j => 1 + 2 * DoublingMST.mstWeight d / radius P Mhat n j)
    (fun T j => N_net_card T _ hd (hrad j)) P.fuel _ 0 _ _ _ hloop
  have hk : St.k < P.fuel := by omega

  set a := expo P St.k with hadef
  have ha0nn : 0 ≤ P.a0 := by rw [ha0]; positivity
  have ha_lo : a' ≤ a := by
    rw [hadef]; unfold expo
    rw [ha0, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk.le) ha'.le
  have ha_hi : a ≤ P.a0 := by
    rw [hadef]; unfold expo
    exact div_le_self ha0nn (one_le_pow₀ (by norm_num))
  have ha0_le : P.a0 ≤ 1 / 10 ^ 6 := by
    have h := haM
    unfold amax at h
    rw [ha0, hfuel]
    calc a' * 10 ^ (⌈1 / P.ε⌉₊ + 2) ≤ 1 / (10 ^ 6 * 10 ^ (⌈1 / P.ε⌉₊ + 2)) * 10 ^ (⌈1 / P.ε⌉₊ + 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 / 10 ^ 6 := by field_simp
  have ha_nn : 0 ≤ a := ha'.le.trans ha_lo
  have ha_half : a ≤ 1 / 2 := by linarith

  set L : ℝ := (Nat.clog 2 n : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set e : ℝ := (2 : ℝ) ^ (a * L / 10) with he
  have hlarge := N_large hε hε7 ha' ha6 ha_lo hnreal hn2
  rw [← hL, ← he] at hlarge
  have he1 : 1 ≤ e := Real.one_le_rpow (by norm_num) (by positivity)
  have he0 : 0 < e := by linarith
  have hpowe : ∀ k : ℕ, e ^ k = (2 : ℝ) ^ (a * L / 10 * k) := fun k => N_rpow_pow _ k
  have hA1 : e ≤ npow n (a / 10) := by
    have := N_npow_le n (a / 10); rwa [show a / 10 * L = a * L / 10 by ring] at this
  have hA2 : npow n (a / 10) ≤ 2 * e := by
    have := N_le_npow n (a / 10); rwa [show a / 10 * L = a * L / 10 by ring] at this
  have hB1 : e ^ 5 ≤ npow n (a / 2) := by
    have := N_npow_le n (a / 2)
    rw [hpowe]; push_cast; rwa [show a * L / 10 * 5 = a / 2 * L by ring]
  have hB2 : npow n (a / 2) ≤ 2 * e ^ 5 := by
    have := N_le_npow n (a / 2)
    rw [hpowe]; push_cast; rwa [show a * L / 10 * 5 = a / 2 * L by ring]
  have hC1 : e ^ 10 ≤ npow n a := by
    have := N_npow_le n a
    rw [hpowe]; push_cast; rwa [show a * L / 10 * 10 = a * L by ring]
  have hC2 : npow n a ≤ 2 * e ^ 10 := by
    have := N_le_npow n a
    rw [hpowe]; push_cast; rwa [show a * L / 10 * 10 = a * L by ring]
  have he20 : (e ^ 10) ^ 2 ≤ 2 * n := by
    rw [← pow_mul, hpowe]
    have h1 : (2 : ℝ) ^ (a * L / 10 * ((10 * 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ L := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; nlinarith
    have h2 : (2 : ℝ) ^ L = (2 : ℝ) ^ (Nat.clog 2 n) := by rw [hL, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (N_pow_clog_le hn2)
  have he10 : 0 < e ^ 10 := by positivity
  have hCn : npow n a ≤ n := by
    have h2 : (npow n a) ^ 2 ≤ (2 * e ^ 10) ^ 2 := pow_le_pow_left₀ (I_npow_pos _).le hC2 2
    have h3 : (2 * e ^ 10) ^ 2 = 4 * (e ^ 10) ^ 2 := by ring
    have h4 : 8 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    exact (pow_le_pow_iff_left₀ (I_npow_pos _).le hnpos.le two_ne_zero).mp (by linarith)
  have h6B : 6 * npow n (a / 2) ≤ n := by
    have h1 : e ^ 5 ≤ e ^ 10 := pow_le_pow_right₀ he1 (by norm_num)
    have h2 : 6 * npow n (a / 2) ≤ 12 * e ^ 10 := by linarith
    have h3 : (12 * e ^ 10) ^ 2 = 144 * (e ^ 10) ^ 2 := by ring
    have h4 : 288 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    have h5 : 12 * e ^ 10 ≤ n :=
      (pow_le_pow_iff_left₀ (by positivity) hnpos.le two_ne_zero).mp (by linarith)
    linarith

  have hlg0 : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
  have he3 : (10 : ℝ) ^ 6 ≤ e ^ 3 := by
    have h1 : 28976 / e ^ 3 ≤ 91 / 100 * P.ε := by
      refine le_trans ?_ hlarge
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ 172 * (64 * (lg n : ℝ) + 3 * ((⌈1 / P.ε⌉₊ + 2 : ℕ) : ℝ)) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 91 / 100 * P.ε * e ^ 3 ≤ 91 / 100 * (1 / 10 ^ 7) * e ^ 3 := by gcongr
    linarith
  have he4 : 1600 < e ^ 4 := by
    have : e ^ 3 ≤ e ^ 4 := pow_le_pow_right₀ he1 (by norm_num)
    linarith

  set Λ : ℝ := 256 * (lg n : ℝ) + 3 * ((⌈1 / P.ε⌉₊ + 2 : ℕ) : ℝ) + 2 with hΛ
  have hbase0 : ((Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2).card : ℝ) ≤
      16 * (n : ℝ) / (npow n P.a0 * 16 * lg n) * (16 * lg n) ^ 2 := hb.2.1
  have hlg1 : (1 : ℝ) ≤ lg n := by exact_mod_cast I_lg_pos n
  have hbase1 : ((Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2).card : ℝ) ≤
      n * (256 * lg n) / e ^ 10 := by
    have hNa : e ^ 10 ≤ npow n P.a0 := hC1.trans (I_npow_mono ha_hi)
    have hNa0 : 0 < npow n P.a0 := I_npow_pos _
    have e1 : 16 * (n : ℝ) / (npow n P.a0 * 16 * lg n) * (16 * lg n) ^ 2 = n * (256 * lg n) / npow n P.a0 := by
      field_simp; ring
    rw [e1] at hbase0
    exact hbase0.trans (div_le_div_of_nonneg_left (by positivity) he10 hNa)
  have hterm : ∀ j ∈ Finset.Ico 0 St.k, 1 + 2 * DoublingMST.mstWeight d / radius P Mhat n j ≤ 3 * n / e ^ 10 := by
    intro j hj
    have hjk : j + 1 ≤ St.k := (Finset.mem_Ico.mp hj).2
    have hex : a ≤ expo P j / 10 := by
      rw [hadef]; unfold expo
      rw [div_div, ← pow_succ]
      exact div_le_div_of_nonneg_left ha0nn (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)
    have hrj : Mhat / n * e ^ 10 ≤ radius P Mhat n j := by
      unfold radius
      exact mul_le_mul_of_nonneg_left (hC1.trans (I_npow_mono hex)) (by positivity)
    have h1 : 2 * DoublingMST.mstWeight d / radius P Mhat n j ≤ 2 * n / e ^ 10 := by
      calc 2 * DoublingMST.mstWeight d / radius P Mhat n j ≤ 2 * Mhat / (Mhat / n * e ^ 10) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hrj
        _ = 2 * n / e ^ 10 := by field_simp
    have h2 : 1 ≤ (n : ℝ) / e ^ 10 := by rw [le_div_iff₀ he10]; linarith
    have h3 : 3 * (n : ℝ) / e ^ 10 = 2 * n / e ^ 10 + n / e ^ 10 := by ring
    linarith
  have hsum : ∑ j ∈ Finset.Ico 0 St.k, (1 + 2 * DoublingMST.mstWeight d / radius P Mhat n j) ≤
      ((⌈1 / P.ε⌉₊ + 2 : ℕ) : ℝ) * (3 * n / e ^ 10) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hfuel]; exact_mod_cast hk.le
  have hs : (St.S.card : ℝ) ≤ n * Λ / e ^ 10 := by
    have e1 : (n : ℝ) * Λ / e ^ 10 = n * (256 * lg n) / e ^ 10 +
        ((⌈1 / P.ε⌉₊ + 2 : ℕ) : ℝ) * (3 * n / e ^ 10) + 2 * (n / e ^ 10) := by rw [hΛ]; ring
    rw [e1]
    have h2 : 1 ≤ (n : ℝ) / e ^ 10 := by rw [le_div_iff₀ he10]; linarith
    have hfix : ((Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n).card : ℝ) ≤
        ((Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2).card : ℝ) + 2 := by
      have h1 := Finset.card_union_le (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2) (fixTwo n)
      have h2 : (fixTwo n).card ≤ 2 := by
        have : fixTwo n ⊆ (Finset.range 2).attachFin (fun m hm => by
            have := Finset.mem_range.1 hm; omega) := by
          intro v hv
          simp only [fixTwo, Finset.mem_filter] at hv
          simp [Finset.mem_attachFin, hv.2]
        exact (Finset.card_le_card this).trans (by simp)
      have : (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2 ∪ fixTwo n).card ≤
          (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∪ ptsOf ωb.2.2).card + 2 := by omega
      exact_mod_cast this
    linarith
  have hsn : (St.S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ St.S).trans (by simp)

  set z := (Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1)).min' hR with hzdef
  have hz : z ∈ St.Sroot := by rw [hSr]; exact Finset.min'_mem _ _
  obtain ⟨E, T, hE, hTE, hTroot, hKR⟩ := N_exists_inst (d := d) (R := St.Sroot) hz
  let I : Inst n := ⟨d, hd, hn2, E, hE, T, hTE⟩
  have hSsub : St.Sroot ∪ St.Ssplit ⊆ St.S := by
    rw [hSr, hSs]; exact Finset.subset_union_left.trans hsub
  have hrootR : I.T.root ∈ St.Sroot := by show T.root ∈ St.Sroot; rw [hTroot]; exact hz
  have hroot : I.T.root ∈ St.S := hSsub (Finset.mem_union_left _ hrootR)
  have hr' : 0 < St.r := by rw [hr]; exact hrad _
  have hnet : ∀ v, ∃ u ∈ St.S ∪ St.N, I.d v u ≤ St.r := by
    intro v; rw [hN, hr]; exact N_net_cover _ _ hd (hrad _).le v
  have hstop' : cutLP I.d (St.S ∪ St.N) - cutLP I.d St.S ≤ St.θ := by rw [hθ]; exact hstop.le
  have hl := him.core_law ωb St hSt
  have hspec := I_parR_spec (d := d) St.Sroot ⟨z, hz⟩
  have hRfix : ∀ r ∈ St.Sroot, St.parR r = r := by rw [hpar]; exact hspec.1
  have hrank : ∀ v, v ∉ St.Sroot → rdepth (RootedKruskalE.kruskalRooted d St.Sroot) St.Sroot (St.parR v) <
      rdepth (RootedKruskalE.kruskalRooted d St.Sroot) St.Sroot v := by
    rw [hpar]; exact fun v hv => (hspec.2 v hv).2
  have hsubT : ∀ v, v ∉ St.Sroot → s(v, St.parR v) ∈ I.E := fun v hv => by
    rw [hpar]; exact hKR (hspec.2 v hv).1
  have htree : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v := by
    intro v hv
    rw [htr, hpar]
    exact (I_ftree_spec (d := d) St.Sroot z hz).2.1 v hv

  have hX0 : 0 < Mhat / n := div_pos hMh0 hnpos
  have hℓpos : 0 < St.ℓ := by rw [hℓ]; exact mul_pos hX0 (I_npow_pos _)
  have hQpos : 0 < St.Q := by rw [hQS, hP.hQ]; norm_num
  have hlam1 : 1 ≤ St.lam := by rw [hlamS, hP.hlam]; norm_num
  have hnapos : 0 < St.na := by rw [hna]; exact I_npow_pos _
  have hnan : St.na ≤ n := by rw [hna]; exact hCn
  have hσpos : 0 < St.σ := by rw [hσ]; positivity
  have he5 : 1600 * e < e ^ 5 := by
    have : e ^ 5 = e * e ^ 4 := by ring
    rw [this]; nlinarith
  have h12 : 12 * St.r < St.ℓ := by
    rw [hr, hℓ]; unfold radius
    have : 12 * npow n (a / 10) < npow n (a / 2) := by linarith
    have e1 : 12 * (Mhat / n * npow n (a / 10)) = Mhat / n * (12 * npow n (a / 10)) := by ring
    rw [e1]; exact mul_lt_mul_of_pos_left this hX0
  have h2lam : 2 * St.lam * St.r < St.ℓ := by
    rw [hlamS, hP.hlam, hr, hℓ]; unfold radius
    have : 800 * npow n (a / 10) < npow n (a / 2) := by linarith
    have e1 : 2 * 400 * (Mhat / n * npow n (a / 10)) = Mhat / n * (800 * npow n (a / 10)) := by ring
    rw [e1]; exact mul_lt_mul_of_pos_left this hX0
  have hμ : (im.core St).μ < 3 * St.r := by have := hl.hμ; linarith
  have hδ : (0 : ℝ) ≤ 6 * (St.S.card : ℝ) / 2 ^ P.g n :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)

  have h := N_assemble (I := I) (rdepth (RootedKruskalE.kruskalRooted d St.Sroot) St.Sroot) hRfix hrank
    hsubT hSsub hrootR htree im hl hroot hr' hnet hstop' (him.cells_law ωb St hSt) (him.cells_pd ωb St hSt)
    (him.KP_bound ωb St hSt) (him.short_adm ωb St hSt) (him.short_opt ωb St hSt) hℓpos hQpos hlam1 hnapos
    hnan hσpos hδ h12 h2lam hμ
  change cutLP d univ - 107 * (DoublingMST.mstWeight d - cutLP d univ) - 18 * St.θ -
      St.Q * cDam St.r St.ℓ (6 * (St.S.card : ℝ) / 2 ^ P.g n) (im.core St).μ *
        (6 * (DoublingMST.mstWeight d - cutLP d univ) + St.θ) -
      2 * DoublingMST.mstWeight d / St.Q - DoublingMST.mstWeight d / St.lam - 9 * n * St.σ -
      errBudget n (DoublingMST.mstWeight d) (cutLP d St.S) St.r St.ℓ St.lam St.na
        (6 * (St.S.card : ℝ) / 2 ^ P.g n) (8 * St.ℓ * St.S.card) (4 * St.S.card) ≤
      MTSPS8E.avg (fun ωc => im.Lobj St ωc) at h

  have hG : (n : ℝ) ^ 2 ≤ 2 ^ P.g n := by
    rw [hgn, pow_mul']
    have h1 : (n : ℝ) + 2 ≤ 2 ^ lg n := by
      unfold lg; exact_mod_cast Nat.le_pow_clog one_lt_two (n + 2)
    exact pow_le_pow_left₀ hnpos.le (by linarith) 2
  have hG0 : (0 : ℝ) < 2 ^ P.g n := by positivity
  have hδℓ : 6 * (St.S.card : ℝ) / 2 ^ P.g n * St.ℓ ≤ St.r := by
    rw [hr, hℓ]; unfold radius
    rw [div_mul_eq_mul_div, div_le_iff₀ hG0]
    have hs0 : (0 : ℝ) ≤ St.S.card := Nat.cast_nonneg _
    have hA1' : 1 ≤ npow n (a / 10) := he1.trans hA1
    have k1 : 6 * (St.S.card : ℝ) * npow n (a / 2) ≤ St.S.card * n := by
      calc 6 * (St.S.card : ℝ) * npow n (a / 2) = St.S.card * (6 * npow n (a / 2)) := by ring
        _ ≤ St.S.card * n := mul_le_mul_of_nonneg_left h6B hs0
    have k2 : (St.S.card : ℝ) * n ≤ n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hsn hnpos.le
    have k3 : (2 : ℝ) ^ P.g n ≤ 2 ^ P.g n * npow n (a / 10) := le_mul_of_one_le_right hG0.le hA1'
    have k4 : 6 * (St.S.card : ℝ) * (Mhat / n * npow n (a / 2)) =
        Mhat / n * (6 * (St.S.card : ℝ) * npow n (a / 2)) := by ring
    have k5 : Mhat / n * npow n (a / 10) * 2 ^ P.g n = Mhat / n * (2 ^ P.g n * npow n (a / 10)) := by ring
    rw [k4, k5]
    exact mul_le_mul_of_nonneg_left (by linarith) hX0.le
  have hcD : cDam St.r St.ℓ (6 * (St.S.card : ℝ) / 2 ^ P.g n) (im.core St).μ ≤ 13 :=
    N_cDam_le _ _ _ _ hr' hℓpos hl.hμ.2 hδℓ

  have hKS : cutLP d St.S ≤ Mhat := (corollary_5_4 d hd St.S).trans (hKM.trans hM1)
  have hB := N_budget n (by omega) Mhat (DoublingMST.mstWeight d) (cutLP d St.S) (St.S.card : ℝ) Λ 400 e
    (npow n (a / 10)) (npow n (a / 2)) (npow n a) (2 ^ P.g n) he1 hA1 hA2 hB1 hB2 hC1 hMh0 hM1 hKS
    (Nat.cast_nonneg _) hs hG (by norm_num)
  have hBe : Mhat * (176 + 72 * 400 + 172 * Λ) / e ^ 3 ≤ 91 / 100 * P.ε * Mhat := by
    have : Mhat * (176 + 72 * 400 + 172 * Λ) / e ^ 3 = Mhat * ((176 + 72 * 400 + 172 * Λ) / e ^ 3) := by
      ring
    rw [this, mul_comm (91 / 100 * P.ε)]
    exact mul_le_mul_of_nonneg_left hlarge hMh0.le
  have hσn : 9 * (n : ℝ) * St.σ = 9 / 100 * P.ε * Mhat := by rw [hσ]; field_simp

  rw [hr, hℓ, hna, hlamS, hP.hlam] at h
  unfold radius at h
  rw [hθ, hQS, hP.hQ, hσn, ← hadef] at h
  have hD0 : 0 ≤ DoublingMST.mstWeight d - cutLP d univ := by linarith
  have hθ0 : 0 ≤ P.ε * Mhat := by positivity
  have hcD' : 400 * cDam St.r St.ℓ (6 * (St.S.card : ℝ) / 2 ^ P.g n) (im.core St).μ *
      (6 * (DoublingMST.mstWeight d - cutLP d univ) + P.ε * Mhat) ≤
      400 * 13 * (6 * (DoublingMST.mstWeight d - cutLP d univ) + P.ε * Mhat) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  rw [hr, hℓ] at hcD'
  unfold radius at hcD'
  rw [← hadef] at hcD'
  unfold errAlg
  simp only
  rw [hP.hQ, hP.hlam]
  linarith

end MTSPS9E

end ASM68



open scoped Classical in
open MTSPS9E MetricTSPSublinear in
theorem solution {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hM2 : Mhat ≤ (1 + c * P.ε) * DoublingMST.mstWeight d) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) :
    cutLP d Finset.univ - errAlg P d Mhat ≤ MTSPS8E.avg (fun ωc => im.Lobj St ωc) :=
  MTSPS9E.lemma_8_1_alg_pf hP hd hM1 hM2 hn im him ωb hb St hSt
