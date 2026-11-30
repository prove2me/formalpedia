-- Prove2me | Definitions.hex_e3.hex_49.Def_SparseIncidenceHom_Lanzinger_Formalized2
-- name    : SparseIncidenceHom_Lanzinger_Formalized2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:32:50.291371+00:00
-- url     : https://prove2.me/theorems/e3494201-14cf-51fc-90d6-21e91aeec8f4
-- title:
--   Lanzinger formalization: balanced bags, minimax and adaptive width (part 2)
-- statement:
--   Second part of the deduction module. It proves that an indicator $\mathbf 1_S$ is a fractional $(\gamma,\theta)$-balanced separator exactly when $S$ is integrally $(\gamma,\theta)$-balanced (Lemma 3.1), the compactness/convexity and minimax argument giving one modular weighting witnessing $\beta_{H,\theta}(\gamma)$ (Lemmas 3.2-3.3), the weighted-centroid balanced bag of a tree decomposition, and $\mathrm{fsep}_{1/2}(H)\le\operatorname{adw}(H)$ (Lemma 3.4).
--
--   **Formalization Note** Supporting library module; split from `Paper/Formalized.lean` for size.
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file Paper/{Formalized}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_8a.hex_e7.Def_SparseIncidenceHom_Lanzinger_Formalized1

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper
namespace Hypergraph

theorem indicator_balance_sum (H : Hypergraph) (γ : ℕ → ℝ) (S : Finset ℕ)
    {e u : ℕ} (he : e ∈ H.edges) (hue : u ∈ H.edge e)
    {K : Finset ℕ} (hK : K ∈ (H.induce (H.vertices \ S)).components) (huK : u ∈ K) :
    (∑ f ∈ H.edges, γ f * H.edgeDistance (indicator S) e f) =
      (∑ f ∈ H.edges, γ f) -
        ∑ f ∈ H.edges.filter (fun f => ¬ Disjoint (H.edge f) K), γ f := by
  calc
    _ = ∑ f ∈ H.edges, γ f * (if ¬ Disjoint (H.edge f) K then 0 else 1) := by
      apply sum_congr rfl
      intro f hf
      rw [H.edgeDistance_indicator_component S he hf hue hK huK]
    _ = _ := by
      rw [sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro f hf
      split_ifs <;> ring

theorem indicator_equivalence (H : Hypergraph) {γ : ℕ → ℝ}
    (hγ : H.EdgeWeight γ) {θ : ℝ} (hθ : 0 < θ ∧ θ < 1)
    {S : Finset ℕ} (hS : S ⊆ H.vertices) :
    H.FractionalBalanced γ θ (indicator S) ↔ H.IntegralBalanced γ θ S := by
  constructor
  · intro hfrac
    refine ⟨hS, ?_⟩
    intro K hK
    obtain ⟨u, huK, _⟩ := (mem_filter.mp hK).2
    have hKV := mem_powerset.mp (mem_filter.mp hK).1
    have huV := (mem_inter.mp (hKV huK)).1
    obtain ⟨e, he, hue⟩ := H.no_isolated u huV
    have hbal := hfrac.2 e he
    rw [H.indicator_balance_sum γ S he hue hK huK] at hbal
    linarith
  · intro hint
    refine ⟨?_, ?_⟩
    · intro v hv
      dsimp [indicator]
      split_ifs <;> norm_num
    · intro e he
      by_cases hES : H.edge e ⊆ S
      · have hsum : (∑ f ∈ H.edges, γ f * H.edgeDistance (indicator S) e f) =
            ∑ f ∈ H.edges, γ f := by
          apply sum_congr rfl
          intro f hf
          rw [H.edgeDistance_indicator S he hf]
          have hnot : ¬ ∃ u ∈ H.edge e, ∃ v ∈ H.edge f,
              u ∉ S ∧ v ∉ S ∧ (H.induce (H.vertices \ S)).primal.Reachable u v := by
            rintro ⟨u, hue, v, hvf, huS, _⟩
            exact huS (hES hue)
          rw [if_neg hnot, mul_one]
        rw [hsum]
        have hprod := mul_nonneg hθ.1.le hγ.2.le
        nlinarith
      · obtain ⟨u, hue, huS⟩ := Finset.not_subset.mp hES
        have huV := H.edge_subset e he hue
        have huJ : u ∈ (H.induce (H.vertices \ S)).vertices :=
          mem_inter.mpr ⟨huV, mem_sdiff.mpr ⟨huV, huS⟩⟩
        obtain ⟨K, hK, huK⟩ := (H.induce (H.vertices \ S)).exists_component_of_mem huJ
        rw [H.indicator_balance_sum γ S he hue hK huK]
        have hbal := hint.2 K hK
        linarith

theorem full_fractional_separator (H : Hypergraph) {γ : ℕ → ℝ}
    (hγ : H.EdgeWeight γ) {θ : ℝ} (hθ : 0 < θ ∧ θ < 1) :
    H.FractionalBalanced γ θ (indicator H.vertices) ∧
      H.coverCost (indicator H.vertices) ≤ H.edges.card := by
  constructor
  · apply (H.indicator_equivalence hγ hθ (Subset.refl _)).mpr
    refine ⟨Subset.refl _, ?_⟩
    intro K hK
    simp [components, induce] at hK
    rcases hK with ⟨rfl, v, hv⟩
    simp at hv
  · have hcover : H.Cover (indicator H.vertices) (fun _ => 1) := by
      refine ⟨by simp, ?_⟩
      intro v hv
      obtain ⟨e, he, hve⟩ := H.no_isolated v hv
      simp only [indicator, if_pos hv]
      exact single_le_sum (f := fun _ : ℕ => (1 : ℝ))
        (s := H.edges.filter (fun e => v ∈ H.edge e)) (fun _ _ => zero_le_one)
        (mem_filter.mpr ⟨he, hve⟩)
    simpa using H.coverCost_le hcover

theorem beta_bounds (H : Hypergraph) {γ : ℕ → ℝ} (hγ : H.EdgeWeight γ)
    {θ : ℝ} (hθ : 0 < θ ∧ θ < 1) : 0 ≤ H.beta θ γ ∧ H.beta θ γ ≤ H.edges.card := by
  have hlo : ∀ r ∈ {r | ∃ x, H.FractionalBalanced γ θ x ∧ r = H.coverCost x}, 0 ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact H.coverCost_nonneg x
  have hfull := H.full_fractional_separator hγ hθ
  refine ⟨Real.sInf_nonneg hlo, ?_⟩
  exact (csInf_le ⟨0, hlo⟩ ⟨indicator H.vertices, hfull.1, rfl⟩).trans hfull.2

theorem beta_le_fsep (H : Hypergraph) {W : Finset ℕ} (hW : W ⊆ H.vertices)
    {γ : ℕ → ℝ} (hγ : (H.induce W).EdgeWeight γ) {θ : ℝ} (hθ : 0 < θ ∧ θ < 1) :
    (H.induce W).beta θ γ ≤ H.fsep θ := by
  refine le_csSup ?_ (Set.mem_insert_of_mem 0 ⟨W, hW, γ, hγ, rfl⟩)
  refine ⟨H.edges.card, ?_⟩
  rintro r (rfl | ⟨U, hU, δ, hδ, rfl⟩)
  · positivity
  · exact ((H.induce U).beta_bounds hδ hθ).2.trans (by
      exact_mod_cast (card_filter_le H.edges (fun e => (H.edge e ∩ U).Nonempty)))

/-- A weighted distance minimizer in a finite tree has no heavy branch. -/
theorem tree_weighted_median {V I : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsTree) (E : Finset I) (a : I → V) (w : I → ℝ)
    (_hw : ∀ e ∈ E, 0 ≤ w e) :
    ∃ t, ∀ s, G.Adj t s →
      (∑ e ∈ E.filter (fun e => G.dist t (a e) = G.dist s (a e) + 1), w e) ≤
        (1 / 2 : ℝ) * ∑ e ∈ E, w e := by
  classical
  let F : V → ℝ := fun t => ∑ e ∈ E, w e * (G.dist t (a e) : ℝ)
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image univ F univ_nonempty
  refine ⟨t, ?_⟩
  intro s hts
  have hstep (e : I) :
      w e * (G.dist s (a e) : ℝ) = w e * (G.dist t (a e) : ℝ) + w e -
        2 * (if G.dist t (a e) = G.dist s (a e) + 1 then w e else 0) := by
    have hd := hG.dist_eq_dist_add_one_of_adj (a e) hts
    rw [SimpleGraph.dist_comm (u := a e) (v := t),
      SimpleGraph.dist_comm (u := a e) (v := s)] at hd
    split_ifs with h
    · have hc : (G.dist t (a e) : ℝ) = (G.dist s (a e) : ℝ) + 1 := by exact_mod_cast h
      rw [hc]
      ring
    · have hc : (G.dist s (a e) : ℝ) = (G.dist t (a e) : ℝ) + 1 := by
        exact_mod_cast hd.resolve_left h
      rw [hc]
      ring
  have heq : F s = F t + (∑ e ∈ E, w e) -
      2 * ∑ e ∈ E.filter (fun e => G.dist t (a e) = G.dist s (a e) + 1), w e := by
    dsimp [F]
    simp_rw [hstep]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_filter]
  have hm := ht s (mem_univ s)
  linarith

/-- In a tree every simple path has shortest length. -/
theorem tree_path_length {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hd⟩ := (hG.connected u v).exists_path_of_dist
  have heq := congrArg Subtype.val (hG.isAcyclic.path_unique ⟨p, hp⟩ ⟨q, hq⟩)
  change p = q at heq
  rw [heq]
  exact hd

/-- Every node reachable from a neighbor while avoiding the root is one step closer
from that neighbor than from the root. -/
theorem tree_branch_distance {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {t r u : V} (htr : G.Adj t r) (hu : u ≠ t)
    (hr : (G.induce {v | v ≠ t}).Reachable ⟨r, htr.ne.symm⟩ ⟨u, hu⟩) :
    G.dist t u = G.dist r u + 1 := by
  classical
  obtain ⟨p, hp, _⟩ := hr.exists_path_of_dist
  let q : G.Walk r u := p.map (SimpleGraph.Embedding.induce {v | v ≠ t}).toHom
  have hq : q.IsPath := SimpleGraph.Walk.map_isPath_of_injective (by intro a b h; exact Subtype.ext h) hp
  have ht : t ∉ q.support := by
    have hs : q.support = p.support.map (fun v => v.val) := SimpleGraph.Walk.support_map _ _
    rw [hs]
    simp only [List.mem_map]
    rintro ⟨v, _, hv⟩
    exact v.property hv
  have hc : (SimpleGraph.Walk.cons htr q).IsPath := by
    exact (SimpleGraph.Walk.cons_isPath_iff htr q).mpr ⟨hq, ht⟩
  rw [← tree_path_length hG hc, ← tree_path_length hG hq]
  simp

theorem TreeDecomposition.same_vertex_avoiding {H : Hypergraph} {n : ℕ}
    (D : H.TreeDecomposition n) (t : Fin (n + 1)) {v : ℕ} (hv : v ∈ H.vertices)
    (hvt : v ∉ D.bag t) {a b : Fin (n + 1)} (ha : v ∈ D.bag a) (hb : v ∈ D.bag b) :
    (D.tree.induce {s | s ≠ t}).Reachable
      ⟨a, fun h => hvt (h ▸ ha)⟩ ⟨b, fun h => hvt (h ▸ hb)⟩ := by
  have hsub : {s | v ∈ D.bag s} ⊆ {s | s ≠ t} := by
    intro s hs hst
    exact hvt (hst ▸ hs)
  exact ((D.running_intersection v hv) ⟨a, ha⟩ ⟨b, hb⟩).map
    (D.tree.induceHomOfLE hsub).toHom

/-- Bags meeting one residual primal component remain connected after deleting the root bag. -/
theorem TreeDecomposition.walk_avoiding {H : Hypergraph} {n : ℕ}
    (D : H.TreeDecomposition n) (t : Fin (n + 1)) {v w : ℕ}
    (p : (H.induce (H.vertices \ D.bag t)).primal.Walk v w)
    (hv : v ∈ (H.induce (H.vertices \ D.bag t)).vertices)
    {a b : Fin (n + 1)} (ha : v ∈ D.bag a) (hb : w ∈ D.bag b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    (D.tree.induce {s | s ≠ t}).Reachable ⟨a, hat⟩ ⟨b, hbt⟩ := by
  induction p generalizing a with
  | nil =>
    exact D.same_vertex_avoiding t (mem_inter.mp hv).1
      (mem_sdiff.mp (mem_inter.mp hv).2).2 ha hb
  | @cons v z w hvz p ih =>
    obtain ⟨e, he, hve, hze⟩ := hvz.2
    obtain ⟨c, hc⟩ := D.edge_covered e (mem_filter.mp he).1
    have hzc : z ∈ D.bag c := hc (mem_inter.mp hze).1
    have hvct : c ≠ t := fun h => (mem_sdiff.mp (mem_inter.mp hv).2).2
      (h ▸ hc (mem_inter.mp hve).1)
    have hz : z ∈ (H.induce (H.vertices \ D.bag t)).vertices :=
      (H.induce (H.vertices \ D.bag t)).edge_subset e he hze
    exact (D.same_vertex_avoiding t (mem_inter.mp hv).1
      (mem_sdiff.mp (mem_inter.mp hv).2).2 ha (hc (mem_inter.mp hve).1)).trans
      (ih hz hzc hb hvct)

theorem balanced_bag (H : Hypergraph) {γ : ℕ → ℝ}
    (hγ : H.EdgeWeight γ) {n : ℕ} (D : H.TreeDecomposition n) :
    ∃ t, H.IntegralBalanced γ (1 / 2) (D.bag t) := by
  classical
  let assign : ℕ → Fin (n + 1) := fun e =>
    if he : e ∈ H.edges then (D.edge_covered e he).choose else 0
  have ha (e : ℕ) (he : e ∈ H.edges) : H.edge e ⊆ D.bag (assign e) := by
    simpa [assign, he] using (D.edge_covered e he).choose_spec
  obtain ⟨t, ht⟩ := tree_weighted_median D.tree D.isTree H.edges assign γ
    (fun e he => (hγ.1 e he).1)
  refine ⟨t, D.bag_subset t, ?_⟩
  intro K hK
  let J := H.induce (H.vertices \ D.bag t)
  have hKJ : K ⊆ J.vertices := mem_powerset.mp (mem_filter.mp hK).1
  obtain ⟨v, hvK, _⟩ := (mem_filter.mp hK).2
  have hv := hKJ hvK
  have hvt : v ∉ D.bag t := (mem_sdiff.mp (mem_inter.mp hv).2).2
  obtain ⟨u, hvu⟩ := D.vertex_covered v (mem_inter.mp hv).1
  have hut : u ≠ t := fun h => hvt (h ▸ hvu)
  obtain ⟨p, hp, _⟩ := (D.isTree.connected t u).exists_path_of_dist
  cases p with
  | nil => exact (hut rfl).elim
  | @cons _ r _ htr p =>
    have hp' := (SimpleGraph.Walk.cons_isPath_iff htr p).mp hp
    have hsupp : ∀ s ∈ p.support, s ∈ {s | s ≠ t} := by
      intro s hs hst
      exact hp'.2 (hst ▸ hs)
    have hru : (D.tree.induce {s | s ≠ t}).Reachable ⟨r, htr.ne.symm⟩ ⟨u, hut⟩ :=
      ⟨p.induce _ hsupp⟩
    have hdrop : H.edges.filter (fun e => ¬ Disjoint (H.edge e) K) ⊆
        H.edges.filter (fun e => D.tree.dist t (assign e) = D.tree.dist r (assign e) + 1) := by
      intro e he
      obtain ⟨heE, heK⟩ := mem_filter.mp he
      obtain ⟨w, hwe, hwK⟩ := not_disjoint_iff.mp heK
      have hw := hKJ hwK
      have hwa : w ∈ D.bag (assign e) := ha e heE hwe
      have hwat : assign e ≠ t := fun h =>
        (mem_sdiff.mp (mem_inter.mp hw).2).2 (h ▸ hwa)
      have hrw : J.primal.Reachable v w :=
        (J.component_mem_iff_reachable hK hvK hw).mp hwK
      have hutow := D.walk_avoiding t hrw.some hv hvu hwa hut hwat
      exact mem_filter.mpr ⟨heE, tree_branch_distance D.isTree htr hwat (hru.trans hutow)⟩
    exact (sum_le_sum_of_subset_of_nonneg hdrop
      (fun e he _ => (hγ.1 e (mem_filter.mp he).1).1)).trans (ht r htr)


/-- Reindex a finite tree while retaining its designated root bag. -/
theorem finite_rooted_tree_decomposition (H : Hypergraph) {T : Type*} [Fintype T] [Nonempty T]
    (G : SimpleGraph T) (hG : G.IsTree) (bag : T → Finset ℕ)
    (hsub : ∀ t, bag t ⊆ H.vertices)
    (hedge : ∀ e ∈ H.edges, ∃ t, H.edge e ⊆ bag t)
    (hvertex : ∀ v ∈ H.vertices, ∃ t, v ∈ bag t)
    (hrun : ∀ v ∈ H.vertices, (G.induce {t | v ∈ bag t}).Preconnected)
    (root : T) (Z : Finset ℕ) (hroot : Z ⊆ bag root)
    (b : Finset ℕ → ℝ) (r : ℝ) (hwidth : ∀ t, b (bag t) ≤ r) :
    ∃ n, ∃ D : H.TreeDecomposition n, ∃ root, Z ⊆ D.bag root ∧
      ∀ t, b (D.bag t) ≤ r := by
  classical
  let n := Fintype.card T - 1
  have hcard : Fintype.card T = n + 1 := by
    dsimp [n]
    have := Fintype.card_pos (α := T)
    omega
  let e : Fin (n + 1) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨n, {
    tree := G.comap e
    isTree := (SimpleGraph.Iso.comap e G).isTree_iff.mpr hG
    bag := fun t => bag (e t)
    bag_subset := fun t => hsub (e t)
    edge_covered := ?_
    vertex_covered := ?_
    running_intersection := ?_ }, e.symm root, by simpa using hroot, fun t => hwidth (e t)⟩
  · intro f hf
    obtain ⟨t, ht⟩ := hedge f hf
    exact ⟨e.symm t, by simpa using ht⟩
  · intro v hv
    obtain ⟨t, ht⟩ := hvertex v hv
    exact ⟨e.symm t, by simpa using ht⟩
  · intro v hv a c
    let f : G.induce {t | v ∈ bag t} →g
        (G.comap e).induce {t | v ∈ bag (e t)} := {
      toFun := fun t => ⟨e.symm t, by
        change v ∈ bag (e (e.symm t.val))
        rw [e.apply_symm_apply]
        exact t.property⟩
      map_rel' := by
        intro a b hab
        change G.Adj (e (e.symm a.val)) (e (e.symm b.val))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hab }
    have hh := (hrun v hv ⟨e a, a.property⟩ ⟨e c, c.property⟩).map f
    have ha : f ⟨e a, a.property⟩ = a := Subtype.ext (e.symm_apply_apply a)
    have hc : f ⟨e c, c.property⟩ = c := Subtype.ext (e.symm_apply_apply c)
    rw [ha, hc] at hh
    exact hh

/-- Reindex a decomposition on any finite nonempty tree to the representation used here. -/
theorem finite_tree_decomposition (H : Hypergraph) {T : Type*} [Fintype T] [Nonempty T]
    (G : SimpleGraph T) (hG : G.IsTree) (bag : T → Finset ℕ)
    (hsub : ∀ t, bag t ⊆ H.vertices)
    (hedge : ∀ e ∈ H.edges, ∃ t, H.edge e ⊆ bag t)
    (hvertex : ∀ v ∈ H.vertices, ∃ t, v ∈ bag t)
    (hrun : ∀ v ∈ H.vertices, (G.induce {t | v ∈ bag t}).Preconnected)
    (b : Finset ℕ → ℝ) (r : ℝ) (hwidth : ∀ t, b (bag t) ≤ r) :
    ∃ n, ∃ D : H.TreeDecomposition n, ∀ t, b (D.bag t) ≤ r := by
  obtain ⟨n, D, _, _, hD⟩ := H.finite_rooted_tree_decomposition G hG bag
    hsub hedge hvertex hrun (Classical.choice inferInstance) ∅ (empty_subset _) b r hwidth
  exact ⟨n, D, hD⟩

/-- Components that share a vertex are equal. -/
theorem component_eq_of_mem (H : Hypergraph) {C K : Finset ℕ}
    (hC : C ∈ H.components) (hK : K ∈ H.components) {v : ℕ}
    (hvC : v ∈ C) (hvK : v ∈ K) : C = K := by
  have hCV := mem_powerset.mp (mem_filter.mp hC).1
  have hKV := mem_powerset.mp (mem_filter.mp hK).1
  ext w
  by_cases hw : w ∈ H.vertices
  · rw [H.component_mem_iff_reachable hC hvC hw, H.component_mem_iff_reachable hK hvK hw]
  · exact iff_of_false (fun h => hw (hCV h)) (fun h => hw (hKV h))

theorem edge_subset_component (H : Hypergraph) {C : Finset ℕ} (hC : C ∈ H.components)
    {e v : ℕ} (he : e ∈ H.edges) (hve : v ∈ H.edge e) (hvC : v ∈ C) : H.edge e ⊆ C := by
  intro w hw
  apply (H.component_mem_iff_reachable hC hvC (H.edge_subset e he hw)).mpr
  by_cases hvw : v = w
  · subst w; exact SimpleGraph.Reachable.refl _
  · exact (show H.primal.Adj v w from ⟨hvw, e, he, hve, hw⟩).reachable

/-- Glue component decompositions without increasing any bag cost. -/
theorem glue_component_decompositions (H : Hypergraph) (b : Finset ℕ → ℝ) (r : ℝ)
    (hzero : b ∅ ≤ r)
    (hcomp : ∀ C ∈ H.components, ∃ n, ∃ D : (H.induce C).TreeDecomposition n,
      ∀ t, b (D.bag t) ≤ r) :
    ∃ n, ∃ D : H.TreeDecomposition n, ∀ t, b (D.bag t) ≤ r := by
  classical
  by_cases hV : H.vertices.Nonempty
  swap
  · have he : H.vertices = ∅ := not_nonempty_iff_eq_empty.mp hV
    exact ⟨0, H.oneBag, fun t => by simpa [oneBag, he] using hzero⟩
  let I := {C // C ∈ H.components}
  obtain ⟨v, hv⟩ := hV
  obtain ⟨C, hC, _⟩ := H.exists_component_of_mem hv
  letI : Nonempty I := ⟨⟨C, hC⟩⟩
  choose n D hD using (fun i : I => hcomp i i.property)
  let T := Σ i : I, Fin (n i + 1)
  letI : Nonempty T := ⟨⟨⟨C, hC⟩, 0⟩⟩
  let G : SimpleGraph T := forestGraph (fun i => (D i).tree)
  obtain ⟨F, hGF, _, hF⟩ := (SimpleGraph.connected_top (V := T)).exists_isTree_le_of_le_of_isAcyclic
    (H := G) le_top (forest_acyclic _ (fun i => (D i).isTree.isAcyclic))
  let bag : T → Finset ℕ := fun t => (D t.1).bag t.2
  have hsub (t : T) : bag t ⊆ H.vertices :=
    fun v hv => (mem_inter.mp ((D t.1).bag_subset t.2 hv)).1
  apply H.finite_tree_decomposition F hF bag hsub _ _ _ b r (fun t => hD t.1 t.2)
  · intro e he
    obtain ⟨v, hve⟩ := H.edge_nonempty e he
    obtain ⟨C, hC, hvC⟩ := H.exists_component_of_mem (H.edge_subset e he hve)
    let i : I := ⟨C, hC⟩
    have heC : H.edge e ⊆ C := H.edge_subset_component hC he hve hvC
    have heJ : e ∈ (H.induce C).edges := mem_filter.mpr ⟨he, ⟨v, mem_inter.mpr ⟨hve, hvC⟩⟩⟩
    obtain ⟨t, ht⟩ := (D i).edge_covered e heJ
    refine ⟨⟨i, t⟩, ?_⟩
    intro v hv
    exact ht (mem_inter.mpr ⟨hv, heC hv⟩)
  · intro v hv
    obtain ⟨C, hC, hvC⟩ := H.exists_component_of_mem hv
    let i : I := ⟨C, hC⟩
    obtain ⟨t, ht⟩ := (D i).vertex_covered v (mem_inter.mpr ⟨hv, hvC⟩)
    exact ⟨⟨i, t⟩, ht⟩
  · intro v hv a c
    rcases a with ⟨⟨i, a⟩, ha⟩
    rcases c with ⟨⟨j, c⟩, hc⟩
    have hvi : v ∈ i.val := (mem_inter.mp ((D i).bag_subset a ha)).2
    have hvj : v ∈ j.val := (mem_inter.mp ((D j).bag_subset c hc)).2
    have hij : i = j := Subtype.ext (H.component_eq_of_mem i.property j.property hvi hvj)
    subst j
    let f : (D i).tree.induce {t | v ∈ (D i).bag t} →g F.induce {t | v ∈ bag t} := {
      toFun := fun t => ⟨⟨i, t.val⟩, t.property⟩
      map_rel' := by intro a b hab; exact hGF ⟨rfl, hab⟩ }
    exact ((D i).running_intersection v (mem_inter.mpr ⟨hv, hvi⟩) ⟨a, ha⟩ ⟨c, hc⟩).map f

theorem optimalWidth_mono_cost (H : Hypergraph) (b c : Finset ℕ → ℝ)
    (hb : ∀ S ⊆ H.vertices, 0 ≤ b S)
    (hbc : ∀ S ⊆ H.vertices, b S ≤ c S) : H.optimalWidth b ≤ H.optimalWidth c := by
  refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
  rintro r ⟨n, D, rfl⟩
  apply (H.optimalWidth_le_bagWidth b hb D).trans
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro r ⟨t, rfl⟩
  exact (hbc _ (D.bag_subset t)).trans (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩)

/-- Passing to infima after gluing needs no attainment of optimal decompositions. -/
theorem optimalWidth_le_components (H : Hypergraph) (b : Finset ℕ → ℝ) (r : ℝ)
    (hb : ∀ S ⊆ H.vertices, 0 ≤ b S) (hzero : b ∅ ≤ r)
    (hcomp : ∀ C ∈ H.components, (H.induce C).optimalWidth b ≤ r) :
    H.optimalWidth b ≤ r := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hrs
  have hlocal : ∀ C ∈ H.components, ∃ n, ∃ D : (H.induce C).TreeDecomposition n,
      ∀ t, b (D.bag t) ≤ s := by
    intro C hC
    have hlo : (H.induce C).optimalWidth b < s := (hcomp C hC).trans_lt hrs
    obtain ⟨r', ⟨n, D, rfl⟩, hD⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ n, ∃ D : (H.induce C).TreeDecomposition n, r = D.bagWidth b}.Nonempty
        from ⟨_, 0, (H.induce C).oneBag, rfl⟩) hlo
    refine ⟨n, D, fun t => ?_⟩
    exact (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩).trans hD.le
  obtain ⟨n, D, hD⟩ := H.glue_component_decompositions b s (hzero.trans hrs.le) hlocal
  apply (H.optimalWidth_le_bagWidth b hb D).trans
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro r ⟨t, rfl⟩
  exact hD t

theorem component_reduction (H : Hypergraph) :
    H.fhw = sSup (insert 0 {r | ∃ C ∈ H.components, r = (H.induce C).fhw}) ∧
    H.adw = sSup (insert 0 {r | ∃ C ∈ H.components, r = (H.induce C).adw}) := by
  let F : Set ℝ := insert 0 {r | ∃ C ∈ H.components, r = (H.induce C).fhw}
  let A : Set ℝ := insert 0 {r | ∃ C ∈ H.components, r = (H.induce C).adw}
  have hFbound : ∀ r ∈ F, r ≤ H.fhw := by
    rintro r (rfl | ⟨C, hC, rfl⟩)
    · exact H.elementary_width_bounds.2.2
    · exact (H.width_hereditary C).2
  have hAbound : ∀ r ∈ A, r ≤ H.adw := by
    rintro r (rfl | ⟨C, hC, rfl⟩)
    · exact H.elementary_width_bounds.1
    · exact (H.width_hereditary C).1
  have hF0 : 0 ≤ sSup F := le_csSup ⟨H.fhw, hFbound⟩ (Set.mem_insert 0 _)
  have hA0 : 0 ≤ sSup A := le_csSup ⟨H.adw, hAbound⟩ (Set.mem_insert 0 _)
  constructor
  · apply le_antisymm _ (csSup_le ⟨0, Set.mem_insert 0 _⟩ hFbound)
    apply H.optimalWidth_le_components H.setCoverCost (sSup F)
      (fun S _ => H.coverCost_nonneg (indicator S))
    · have hz : H.setCoverCost ∅ = 0 :=
        H.coverCost_eq_zero_of_nonpos (by simp [indicator])
      exact hz ▸ hF0
    · intro C hC
      have hm : (H.induce C).fhw ≤ sSup F :=
        le_csSup ⟨H.fhw, hFbound⟩ (Set.mem_insert_of_mem 0 ⟨C, hC, rfl⟩)
      apply le_trans _ hm
      apply (H.induce C).optimalWidth_mono_cost H.setCoverCost (H.induce C).setCoverCost
        (fun S _ => H.coverCost_nonneg (indicator S))
      intro S hS
      exact (H.cover_restriction (fun v hv => (mem_inter.mp (hS hv)).2)).ge
  · apply le_antisymm _ (csSup_le ⟨0, Set.mem_insert 0 _⟩ hAbound)
    have hz : H.ModularWeight (fun _ => 0) := ⟨by simp, by simp⟩
    refine csSup_le ⟨_, _, hz, rfl⟩ ?_
    rintro r ⟨w, hw, rfl⟩
    apply H.optimalWidth_le_components (modularValue w) (sSup A)
      (fun S _ => sum_nonneg (fun v _ => hw.1 v))
      (by simpa [modularValue] using hA0)
    intro C hC
    have hwC : (H.induce C).ModularWeight w := by
      refine ⟨hw.1, ?_⟩
      intro e he
      exact (sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun v _ _ => hw.1 v)).trans (hw.2 e (mem_filter.mp he).1)
    exact ((H.induce C).optimal_modular_le_adw hwC).trans
      (le_csSup ⟨H.adw, hAbound⟩ (Set.mem_insert_of_mem 0 ⟨C, hC, rfl⟩))


@[simp] theorem setCoverCost_empty (H : Hypergraph) : H.setCoverCost ∅ = 0 :=
  H.coverCost_eq_zero_of_nonpos (by simp [indicator])

theorem setCoverCost_mono (H : Hypergraph) {A B : Finset ℕ} (h : A ⊆ B) :
    H.setCoverCost A ≤ H.setCoverCost B := by
  apply H.coverCost_mono
  intro v hv
  by_cases ha : v ∈ A
  · simp [indicator, ha, h ha]
  · simp only [indicator, if_neg ha]; split_ifs <;> norm_num

theorem setCoverCost_union_le (H : Hypergraph) (A B : Finset ℕ) :
    H.setCoverCost (A ∪ B) ≤ H.setCoverCost A + H.setCoverCost B := by
  apply le_trans _ (H.coverCost_add_le (indicator A) (indicator B))
  apply H.coverCost_mono
  intro v hv
  simp only [indicator, mem_union, Pi.add_apply]
  split_ifs <;> simp_all

theorem setCoverCost_singleton_le (H : Hypergraph) {v : ℕ} (hv : v ∈ H.vertices) :
    H.setCoverCost {v} ≤ 1 := by
  obtain ⟨e, he, hve⟩ := H.no_isolated v hv
  have hh : H.Cover (indicator {v}) (Pi.single e 1) := by
    refine ⟨?_, ?_⟩
    · intro f hf; simp only [Pi.single_apply]; split_ifs <;> norm_num
    · intro u hu
      by_cases huv : u = v
      · subst u; simp [indicator, Pi.single_apply, he, hve]
      · simp only [indicator, mem_singleton, if_neg huv]
        apply sum_nonneg
        intro f hf; simp only [Pi.single_apply]; split_ifs <;> norm_num
  simpa [setCoverCost, Pi.single_apply, he] using H.coverCost_le hh

theorem cover_mass_ge_one (H : Hypergraph) {Z : Finset ℕ} {γ : ℕ → ℝ}
    (hZ : Z ⊆ H.vertices) (hne : Z.Nonempty) (hγ : H.Cover (indicator Z) γ) :
    1 ≤ ∑ e ∈ H.edges, γ e := by
  obtain ⟨v, hv⟩ := hne
  have hh := hγ.2 v (hZ hv)
  simp only [indicator, if_pos hv] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun e he _ => hγ.1 e he))

theorem induce_induce (H : Hypergraph) (W U : Finset ℕ) :
    (H.induce W).induce U = H.induce (W ∩ U) := by
  have hv : (H.vertices ∩ W) ∩ U = H.vertices ∩ (W ∩ U) := inter_assoc _ _ _
  have he : (H.edges.filter (fun e => (H.edge e ∩ W).Nonempty)).filter
      (fun e => ((H.edge e ∩ W) ∩ U).Nonempty) =
      H.edges.filter (fun e => (H.edge e ∩ (W ∩ U)).Nonempty) := by
    ext e
    simp only [mem_filter, inter_assoc]
    constructor
    · tauto
    · rintro ⟨he, v, hv⟩
      exact ⟨⟨he, v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩⟩, v, hv⟩
  cases H
  simp only [induce] at hv he ⊢
  congr 1
  funext e
  exact inter_assoc _ _ _

theorem full_integral_separator (H : Hypergraph) (γ : ℕ → ℝ) (η : ℝ) :
    H.IntegralBalanced γ η H.vertices := by
  refine ⟨Subset.refl _, ?_⟩
  intro K hK
  simp [components, induce] at hK
  rcases hK with ⟨rfl, v, hv⟩
  simp at hv

theorem integralOptimum_bounds (H : Hypergraph) (γ : ℕ → ℝ) {η : ℝ}
    (hγ : H.EdgeWeight γ) (hη : 0 < η ∧ η < 1) :
    0 ≤ H.integralOptimum η γ ∧ H.integralOptimum η γ ≤ H.edges.card := by
  have hn : ∀ r ∈ {r | ∃ S, H.IntegralBalanced γ η S ∧ r = H.setCoverCost S}, 0 ≤ r := by
    rintro r ⟨S, _, rfl⟩; exact H.coverCost_nonneg _
  constructor
  · exact le_csInf ⟨_, H.vertices, H.full_integral_separator γ η, rfl⟩ hn
  · exact (csInf_le ⟨0, hn⟩ ⟨H.vertices, H.full_integral_separator γ η, rfl⟩).trans
      (H.full_fractional_separator hγ hη).2

theorem sep_bounds (H : Hypergraph) {η : ℝ} (hη : 0 < η ∧ η < 1) :
    0 ≤ H.sep η ∧ H.sep η ≤ H.edges.card := by
  have hb : ∀ r ∈ insert 0 {r | ∃ W ⊆ H.vertices, ∃ γ,
      (H.induce W).EdgeWeight γ ∧ r = (H.induce W).integralOptimum η γ},
      r ≤ (H.edges.card : ℝ) := by
    rintro r (rfl | ⟨W, hW, γ, hγ, rfl⟩)
    · positivity
    · exact ((H.induce W).integralOptimum_bounds γ hγ hη).2.trans (by
        exact_mod_cast card_filter_le H.edges (fun e => (H.edge e ∩ W).Nonempty))
  exact ⟨le_csSup ⟨_, hb⟩ (Set.mem_insert 0 _), csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩

theorem exists_separator_lt (H : Hypergraph) {W : Finset ℕ} (hW : W ⊆ H.vertices)
    {γ : ℕ → ℝ} (hγ : (H.induce W).EdgeWeight γ) {η r : ℝ}
    (hη : 0 < η ∧ η < 1) (hr : H.sep η < r) :
    ∃ S, (H.induce W).IntegralBalanced γ η S ∧ H.setCoverCost S < r := by
  have hb : BddAbove (insert 0 {r | ∃ W ⊆ H.vertices, ∃ γ,
      (H.induce W).EdgeWeight γ ∧ r = (H.induce W).integralOptimum η γ}) := by
    refine ⟨H.edges.card, ?_⟩
    rintro r (rfl | ⟨U, hU, δ, hδ, rfl⟩)
    · positivity
    · exact ((H.induce U).integralOptimum_bounds δ hδ hη).2.trans (by
        exact_mod_cast card_filter_le H.edges (fun e => (H.edge e ∩ U).Nonempty))
  have hh : (H.induce W).integralOptimum η γ < r :=
    (le_csSup hb (Set.mem_insert_of_mem 0 ⟨W, hW, γ, hγ, rfl⟩)).trans_lt hr
  obtain ⟨_, ⟨S, hS, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
    (show {r | ∃ S, (H.induce W).IntegralBalanced γ η S ∧
      r = (H.induce W).setCoverCost S}.Nonempty from
      ⟨_, (H.induce W).vertices, (H.induce W).full_integral_separator γ η, rfl⟩) hh
  refine ⟨S, hS, ?_⟩
  rwa [H.cover_restriction (fun v hv => (mem_inter.mp (hS.1 hv)).2)] at hc

theorem primal_induce_mono (H : Hypergraph) {U W : Finset ℕ} (hUW : U ⊆ W) :
    (H.induce U).primal ≤ (H.induce W).primal := by
  rintro u v ⟨hne, e, he, hue, hve⟩
  refine ⟨hne, e, mem_filter.mpr ⟨(mem_filter.mp he).1, u, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact mem_inter.mpr ⟨(mem_inter.mp hue).1, hUW (mem_inter.mp hue).2⟩
    | exact mem_inter.mpr ⟨(mem_inter.mp hve).1, hUW (mem_inter.mp hve).2⟩

theorem component_induce_mono (H : Hypergraph) {U W K : Finset ℕ} (hUW : U ⊆ W)
    (hK : K ∈ (H.induce U).components) :
    ∃ C ∈ (H.induce W).components, K ⊆ C := by
  have hsub := mem_powerset.mp (mem_filter.mp hK).1
  obtain ⟨v, hv, _⟩ := (mem_filter.mp hK).2
  have hvW : v ∈ (H.induce W).vertices :=
    mem_inter.mpr ⟨(mem_inter.mp (hsub hv)).1, hUW (mem_inter.mp (hsub hv)).2⟩
  obtain ⟨C, hC, hvC⟩ := (H.induce W).exists_component_of_mem hvW
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hzW : z ∈ (H.induce W).vertices :=
    mem_inter.mpr ⟨(mem_inter.mp (hsub hz)).1, hUW (mem_inter.mp (hsub hz)).2⟩
  apply ((H.induce W).component_mem_iff_reachable hC hvC hzW).mpr
  have hh := ((H.induce U).component_mem_iff_reachable hK hv (hsub hz)).mp hz
  exact ⟨hh.some.mapLe (H.primal_induce_mono hUW)⟩

def boundary (H : Hypergraph) (B K : Finset ℕ) : Finset ℕ :=
  B.filter (fun z => ∃ v ∈ K, H.primal.Adj z v)

theorem cover_inter_le_mass (H : Hypergraph) {Z K : Finset ℕ} {γ : ℕ → ℝ}
    (hγ : H.Cover (indicator Z) γ) : H.setCoverCost (Z ∩ K) ≤
      ∑ e ∈ H.edges.filter (fun e => ¬ Disjoint (H.edge e) K), γ e := by
  let δ : ℕ → ℝ := fun e => if ¬ Disjoint (H.edge e) K then γ e else 0
  have hδ : H.Cover (indicator (Z ∩ K)) δ := by
    refine ⟨?_, ?_⟩
    · intro e he
      dsimp [δ]; split_ifs
      · exact le_rfl
      · exact hγ.1 e he
    · intro v hv
      by_cases hvZK : v ∈ Z ∩ K
      · have hh := hγ.2 v hv
        simp only [indicator, if_pos (mem_inter.mp hvZK).1] at hh
        simp only [indicator, if_pos hvZK]
        convert hh using 1
        apply sum_congr rfl
        intro e he
        exact if_pos (not_disjoint_iff.mpr ⟨v, (mem_filter.mp he).2, (mem_inter.mp hvZK).2⟩)
      · simp only [indicator, if_neg hvZK]
        apply sum_nonneg
        intro e he
        dsimp [δ]; split_ifs
        · exact le_rfl
        · exact hγ.1 e (mem_filter.mp he).1
  have hh := H.coverCost_le hδ
  simpa [setCoverCost, δ, sum_filter] using hh

/-- One step of the recursion, including the inherited boundary invariant. -/
theorem recursive_bag_step (H : Hypergraph) {η r : ℝ} (hη : 0 < η ∧ η < 1)
    (hr : H.sep η < r) {W Z : Finset ℕ} (hW : W ⊆ H.vertices) (hZ : Z ⊆ W)
    (hcost : H.setCoverCost Z ≤ (r + 1) / (1 - η)) {u : ℕ} (hu : u ∈ W \ Z) :
    ∃ B, Z ⊆ B ∧ B ⊆ W ∧ u ∈ B ∧
      H.setCoverCost B ≤ (r + 1) / (1 - η) + r + 1 ∧
      ∀ K ∈ (H.induce (W \ B)).components,
        H.setCoverCost ((H.induce W).boundary B K) ≤ (r + 1) / (1 - η) := by
  let L := (r + 1) / (1 - η)
  have hr0 : 0 ≤ r := (H.sep_bounds hη).1.trans hr.le
  have hden : 0 < 1 - η := sub_pos.mpr hη.2
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hden.le
  have hL : L = r + 1 + η * L := by
    dsimp [L]; field_simp [ne_of_gt hden]; ring
  have huW : u ∈ W := (mem_sdiff.mp hu).1
  have huV := hW huW
  by_cases hZe : Z = ∅
  · subst Z
    refine ⟨{u}, empty_subset _, singleton_subset_iff.mpr huW, mem_singleton_self _, ?_, ?_⟩
    · exact (H.setCoverCost_singleton_le huV).trans (by change 1 ≤ L + r + 1; linarith)
    · intro K hK
      have hh := (H.setCoverCost_mono (filter_subset (fun z => ∃ v ∈ K,
        (H.induce W).primal.Adj z v) {u})).trans (H.setCoverCost_singleton_le huV)
      exact hh.trans (by change 1 ≤ L; nlinarith)
  · have hZJ : Z ⊆ (H.induce W).vertices := fun v hv => mem_inter.mpr ⟨hW (hZ hv), hZ hv⟩
    obtain ⟨γ, hγ, hγ1, hγcost⟩ := (H.induce W).coverCost_attained
      (x := indicator Z) (by intro v hv; simp only [indicator]; split_ifs <;> norm_num)
    have hγmass : 0 < ∑ e ∈ (H.induce W).edges, γ e :=
      lt_of_lt_of_le (by norm_num) ((H.induce W).cover_mass_ge_one hZJ
        (nonempty_iff_ne_empty.mpr hZe) hγ)
    have hγweight : (H.induce W).EdgeWeight γ :=
      ⟨fun e he => ⟨hγ.1 e he, hγ1 e he⟩, hγmass⟩
    obtain ⟨S, hS, hScost⟩ := H.exists_separator_lt hW hγweight hη hr
    have hSW : S ⊆ W := fun v hv => (mem_inter.mp (hS.1 hv)).2
    have hmass : (∑ e ∈ (H.induce W).edges, γ e) = H.setCoverCost Z := by
      rw [← hγcost]
      exact H.cover_restriction hZ
    let B := Z ∪ S ∪ {u}
    have hBW : B ⊆ W := union_subset (union_subset hZ hSW) (singleton_subset_iff.mpr huW)
    refine ⟨B, subset_trans subset_union_left subset_union_left, hBW, by simp [B], ?_, ?_⟩
    · exact (H.setCoverCost_union_le (Z ∪ S) {u}).trans (by
        have hh := H.setCoverCost_union_le Z S
        have hs := H.setCoverCost_singleton_le huV
        dsimp [L] at *
        linarith)
    · intro K hK
      have hSB : S ⊆ B := subset_trans subset_union_right subset_union_left
      have hsmall : W \ B ⊆ W \ S := fun v hv =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun hs => (mem_sdiff.mp hv).2 (hSB hs)⟩
      obtain ⟨C, hC, hKC⟩ := H.component_induce_mono hsmall hK
      have hWcap : H.vertices ∩ W = W := inter_eq_right.mpr hW
      have hC' : C ∈ ((H.induce W).induce ((H.induce W).vertices \ S)).components := by
        rw [H.induce_induce]
        have hid : W ∩ (W \ S) = W \ S := inter_eq_right.mpr sdiff_subset
        change C ∈ (H.induce (W ∩ ((H.vertices ∩ W) \ S))).components
        rw [hWcap, hid]
        exact hC
      have hCsub : C ⊆ (H.induce (W \ S)).vertices := mem_powerset.mp (mem_filter.mp hC).1
      have hcontain : (H.induce W).boundary B K ⊆ S ∪ {u} ∪ (Z ∩ C) := by
        intro z hz
        obtain ⟨hzB, v, hvK, hzv⟩ := mem_filter.mp hz
        by_cases hzS : z ∈ S
        · exact mem_union_left _ (mem_union_left _ hzS)
        by_cases hzu : z = u
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr hzu))
        have hzZ : z ∈ Z := by simpa [B, hzS, hzu] using hzB
        have hzJ : z ∈ (H.induce (W \ S)).vertices := mem_inter.mpr ⟨hW (hZ hzZ), mem_sdiff.mpr ⟨hZ hzZ, hzS⟩⟩
        have hvC := hKC hvK
        have hvWS := (mem_inter.mp (hCsub hvC)).2
        have hadj : (H.induce (W \ S)).primal.Adj v z :=
          (H.primal_induce_adj _ hvWS (mem_sdiff.mpr ⟨hZ hzZ, hzS⟩)).mpr
            ((H.primal_induce_adj W (hZ hzZ) (mem_sdiff.mp hvWS).1).mp hzv).symm
        have hzC := ((H.induce (W \ S)).component_mem_iff_reachable hC hvC hzJ).mpr hadj.reachable
        exact mem_union_right _ (mem_inter.mpr ⟨hzZ, hzC⟩)
      have hZC : H.setCoverCost (Z ∩ C) ≤ η * H.setCoverCost Z := by
        rw [← H.cover_restriction (inter_subset_left.trans hZ)]
        exact ((H.induce W).cover_inter_le_mass hγ).trans (by simpa [hmass] using hS.2 C hC')
      calc
        H.setCoverCost ((H.induce W).boundary B K) ≤ H.setCoverCost (S ∪ {u} ∪ (Z ∩ C)) := H.setCoverCost_mono hcontain
        _ ≤ H.setCoverCost (S ∪ {u}) + H.setCoverCost (Z ∩ C) := H.setCoverCost_union_le _ _
        _ ≤ r + 1 + η * L := by
          have hh := H.setCoverCost_union_le S {u}
          have hs := H.setCoverCost_singleton_le huV
          have hz := mul_le_mul_of_nonneg_left hcost hη.1.le
          change H.setCoverCost Z ≤ L at hcost
          change H.setCoverCost (S ∪ {u}) + H.setCoverCost (Z ∩ C) ≤ r + 1 + η * L
          nlinarith
        _ = _ := hL.symm

/-- The residual component is exactly the interior of its child instance. -/
theorem child_geometry (H : Hypergraph) {W B K : Finset ℕ}
    (hBW : B ⊆ W) (hK : K ∈ (H.induce (W \ B)).components) :
    (K ∪ (H.induce W).boundary B K) ⊆ W ∧
    (K ∪ (H.induce W).boundary B K) \ (H.induce W).boundary B K = K ∧
    (K ∪ (H.induce W).boundary B K) ∩ B = (H.induce W).boundary B K := by
  have hsub : K ⊆ W \ B := fun v hv =>
    (mem_inter.mp (mem_powerset.mp (mem_filter.mp hK).1 hv)).2
  have hbd : (H.induce W).boundary B K ⊆ B := filter_subset _ _
  refine ⟨union_subset (hsub.trans sdiff_subset) (hbd.trans hBW), ?_, ?_⟩
  · ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hv | hv, hn⟩
      · exact hv
      · exact (hn hv).elim
    · intro hv
      exact ⟨Or.inl hv, fun hb => (mem_sdiff.mp (hsub hv)).2 (hbd hb)⟩
  · ext v
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hv | hv, hb⟩
      · exact ((mem_sdiff.mp (hsub hv)).2 hb).elim
      · exact hv
    · intro hv
      exact ⟨Or.inr hv, hbd hv⟩

/-- Removing the pivot makes every recursive call strictly smaller. -/
theorem child_card_lt (H : Hypergraph) {W Z B K : Finset ℕ} {u : ℕ}
    (hZB : Z ⊆ B) (hu : u ∈ W \ Z) (huB : u ∈ B)
    (hK : K ∈ (H.induce (W \ B)).components) : K.card < (W \ Z).card := by
  have hsub : K ⊆ W \ B := fun v hv =>
    (mem_inter.mp (mem_powerset.mp (mem_filter.mp hK).1 hv)).2
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hsub hv)).1,
      fun hz => (mem_sdiff.mp (hsub hv)).2 (hZB hz)⟩
  · intro heq
    have huK : u ∈ K := heq ▸ hu
    exact (mem_sdiff.mp (hsub huK)).2 huB

/-- A hyperedge outside the root bag lies in one component together with its boundary. -/
theorem edge_in_child (H : Hypergraph) {W B : Finset ℕ}
    {e : ℕ} (he : e ∈ (H.induce W).edges) (hn : ¬ (H.induce W).edge e ⊆ B) :
    ∃ K ∈ (H.induce (W \ B)).components,
      (H.induce W).edge e ⊆ K ∪ (H.induce W).boundary B K := by
  obtain ⟨v, hve, hvB⟩ := not_subset.mp hn
  have hvJ := (H.induce W).edge_subset e he hve
  have hvR : v ∈ (H.induce (W \ B)).vertices :=
    mem_inter.mpr ⟨(mem_inter.mp hvJ).1, mem_sdiff.mpr ⟨(mem_inter.mp hvJ).2, hvB⟩⟩
  obtain ⟨K, hK, hvK⟩ := (H.induce (W \ B)).exists_component_of_mem hvR
  refine ⟨K, hK, ?_⟩
  intro z hze
  by_cases hzB : z ∈ B
  · apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hzB, v, hvK, ?_⟩
    exact ⟨fun hzv => hvB (hzv ▸ hzB), e, he, hze, hve⟩
  · apply mem_union_left
    have heR : e ∈ (H.induce (W \ B)).edges :=
      mem_filter.mpr ⟨(mem_filter.mp he).1,
        v, mem_inter.mpr ⟨(mem_inter.mp hve).1, (mem_inter.mp hvR).2⟩⟩
    exact (H.induce (W \ B)).edge_subset_component hK heR
      (mem_inter.mpr ⟨(mem_inter.mp hve).1, (mem_inter.mp hvR).2⟩) hvK
      (mem_inter.mpr ⟨(mem_inter.mp hze).1, mem_sdiff.mpr ⟨(mem_inter.mp hze).2, hzB⟩⟩)

/-- Join a family of trees by edges from one designated root to all other roots. -/
theorem rooted_forest_tree {I : Type*} {V : I → Type*}
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).IsTree)
    (root : ∀ i, V i) (o : I) :
    ∃ F : SimpleGraph (Sigma V), F.IsTree ∧ forestGraph G ≤ F ∧
      ∀ i, i ≠ o → F.Adj ⟨o, root o⟩ ⟨i, root i⟩ := by
  classical
  let c : Sigma V := ⟨o, root o⟩
  let q : I → Sigma V := fun i => ⟨i, root i⟩
  let A := forestGraph G
  let M := A ⊔ ⨆ i, SimpleGraph.edge c (q i)
  have hedge (i : I) (hi : i ≠ o) : M.Adj c (q i) := by
    apply Or.inr
    rw [SimpleGraph.iSup_adj]
    refine ⟨i, (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
    intro heq
    exact hi (congrArg Sigma.fst heq).symm
  have hinside (i : I) (a b : V i) : M.Reachable ⟨i, a⟩ ⟨i, b⟩ := by
    let f : G i →g A := {
      toFun := fun v => ⟨i, v⟩
      map_rel' := fun h => ⟨rfl, h⟩ }
    exact (((hG i).connected a b).map f).mono le_sup_left
  have htoc (a : Sigma V) : M.Reachable a c := by
    have hh := hinside a.1 a.2 (root a.1)
    by_cases hi : a.1 = o
    · cases a with
      | mk i v =>
        dsimp at hi
        subst i
        exact hh
    · exact hh.trans (hedge a.1 hi).symm.reachable
  letI : Nonempty (Sigma V) := ⟨c⟩
  have hM : M.Connected := ⟨fun a b => (htoc a).trans (htoc b).symm⟩
  obtain ⟨F, hAF, hFM, hF⟩ := hM.exists_isTree_le_of_le_of_isAcyclic
    (H := A) le_sup_left (forest_acyclic G (fun i => (hG i).isAcyclic))
  refine ⟨F, hF, hAF, ?_⟩
  intro i hi
  by_contra hn
  have hstay {a b : Sigma V} (ha : a.1 = i) (hab : F.Adj a b) : b.1 = i := by
    rcases hFM hab with hab' | hab'
    · obtain ⟨heq, _⟩ := hab'
      exact heq.symm.trans ha
    · rw [SimpleGraph.iSup_adj] at hab'
      obtain ⟨j, hj⟩ := hab'
      rcases ((SimpleGraph.edge_adj _ _ _ _).mp hj).1 with ⟨hac, hbq⟩ | ⟨haq, hbc⟩
      · exact (hi (ha.symm.trans (congrArg Sigma.fst hac))).elim
      · have hji : j = i := (congrArg Sigma.fst haq).symm.trans ha
        subst j
        have hh : F.Adj (q i) c := by simpa only [haq, hbc] using hab
        exact (hn hh.symm).elim
  have hpath {a b : Sigma V} (p : F.Walk a b) (ha : a.1 = i) : b.1 = i := by
    induction p with
    | nil => exact ha
    | cons hab p ih => exact ih (hstay ha hab)
  exact hi (hpath (hF.connected (q i) c).some rfl).symm

/-- Rooted gluing preserves running intersection when shared vertices occur in the roots. -/
theorem glue_rooted_bags (H : Hypergraph) {I : Type*} [Fintype I]
    {V : I → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).IsTree)
    (bag : ∀ i, V i → Finset ℕ) (root : ∀ i, V i) (o : I)
    (hsub : ∀ i t, bag i t ⊆ H.vertices)
    (hedge : ∀ e ∈ H.edges, ∃ i t, H.edge e ⊆ bag i t)
    (hvertex : ∀ v ∈ H.vertices, ∃ i t, v ∈ bag i t)
    (hrun : ∀ i v, (G i |>.induce {t | v ∈ bag i t}).Preconnected)
    (hlocal : ∀ i t, bag i t ∩ bag o (root o) ⊆ bag i (root i))
    (hoverlap : ∀ i j, i ≠ j → ∀ a c, bag i a ∩ bag j c ⊆ bag o (root o))
    (b : Finset ℕ → ℝ) (r : ℝ) (hwidth : ∀ i t, b (bag i t) ≤ r) :
    ∃ n, ∃ D : H.TreeDecomposition n, ∃ t, bag o (root o) ⊆ D.bag t ∧
      ∀ t, b (D.bag t) ≤ r := by
  classical
  obtain ⟨F, hF, hGF, hstar⟩ := rooted_forest_tree G hG root o
  letI : Nonempty (Sigma V) := ⟨⟨o, root o⟩⟩
  let bags : Sigma V → Finset ℕ := fun t => bag t.1 t.2
  have hwithin (i : I) (v : ℕ) (a c : V i) (ha : v ∈ bag i a) (hc : v ∈ bag i c) :
      (F.induce {t | v ∈ bags t}).Reachable ⟨⟨i, a⟩, ha⟩ ⟨⟨i, c⟩, hc⟩ := by
    let f : (G i).induce {t | v ∈ bag i t} →g F.induce {t | v ∈ bags t} := {
      toFun := fun t => ⟨⟨i, t.val⟩, t.property⟩
      map_rel' := fun hab => hGF ⟨rfl, hab⟩ }
    exact (hrun i v ⟨a, ha⟩ ⟨c, hc⟩).map f
  apply H.finite_rooted_tree_decomposition F hF bags (fun t => hsub t.1 t.2)
    (by intro e he; obtain ⟨i,t,ht⟩ := hedge e he; exact ⟨⟨i,t⟩, ht⟩)
    (by intro v hv; obtain ⟨i,t,ht⟩ := hvertex v hv; exact ⟨⟨i,t⟩, ht⟩)
    _ ⟨o,root o⟩ (bag o (root o)) (Subset.refl _) b r (fun t => hwidth t.1 t.2)
  intro v hv a c
  by_cases hi : a.val.1 = c.val.1
  · obtain ⟨⟨i,a⟩,ha⟩ := a
    obtain ⟨⟨j,c⟩,hc⟩ := c
    dsimp at hi
    subst j
    exact hwithin i v a c ha hc
  · have hvroot : v ∈ bag o (root o) := hoverlap _ _ hi _ _ (mem_inter.mpr ⟨a.property,c.property⟩)
    have htoc (t : {t : Sigma V // v ∈ bags t}) :
        (F.induce {t | v ∈ bags t}).Reachable t ⟨⟨o,root o⟩,hvroot⟩ := by
      obtain ⟨⟨i,t⟩,ht⟩ := t
      have hri : v ∈ bag i (root i) := hlocal i t (mem_inter.mpr ⟨ht,hvroot⟩)
      have hh := hwithin i v t (root i) ht hri
      by_cases hio : i = o
      · subst i
        exact hh
      · exact hh.trans (show (F.induce {t | v ∈ bags t}).Adj
          ⟨⟨i,root i⟩,hri⟩ ⟨⟨o,root o⟩,hvroot⟩ from (hstar i hio).symm).reachable
    exact (htoc a).trans (htoc c).symm

end Hypergraph
end Paper


