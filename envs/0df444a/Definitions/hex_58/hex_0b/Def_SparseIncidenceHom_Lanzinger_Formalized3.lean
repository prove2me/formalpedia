-- Prove2me | Definitions.hex_58.hex_0b.Def_SparseIncidenceHom_Lanzinger_Formalized3
-- name    : SparseIncidenceHom_Lanzinger_Formalized3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:04:42.006599+00:00
-- url     : https://prove2.me/theorems/580b2fc7-2cc3-45d4-9589-6e406e320cdc
-- title:
--   Lanzinger formalization: separator recursion and main deduction (part 3)
-- statement:
--   Third part of the deduction module. It builds a tree decomposition from balanced separators by the rooted recursion of Marx (Lemma 3.6 style: bags of cost at most $2r/(1-\eta)+r$), and deduces `BalancedRounding → MainWidthComparison`, i.e. Theorem 1.1 from the rounding theorem.
--
--   **Formalization Note** Supporting library module; split from `Paper/Formalized.lean` for size.
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file(s) Paper/{Formalized}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_e3.hex_49.Def_SparseIncidenceHom_Lanzinger_Formalized2

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper
namespace Hypergraph

/-- The rooted invariant used in the LaTeX separator recursion. -/
theorem recursive_rooted_decomposition (H : Hypergraph) {η r : ℝ}
    (hη : 0 < η ∧ η < 1) (hr : H.sep η < r)
    (W Z : Finset ℕ) (hW : W ⊆ H.vertices) (hZ : Z ⊆ W)
    (hcost : H.setCoverCost Z ≤ (r + 1) / (1 - η)) :
    ∃ n, ∃ D : (H.induce W).TreeDecomposition n, ∃ root, Z ⊆ D.bag root ∧
      ∀ t, H.setCoverCost (D.bag t) ≤ (r + 1) / (1 - η) + r + 1 := by
  classical
  generalize hm : (W \ Z).card = m
  induction m using Nat.strong_induction_on generalizing W Z with
  | h m ih =>
    have hr0 : 0 ≤ r := (H.sep_bounds hη).1.trans hr.le
    by_cases hWZ : W = Z
    · subst Z
      refine ⟨0, (H.induce W).oneBag, 0, ?_, ?_⟩
      · simpa [oneBag, induce, inter_eq_right.mpr hW]
      · intro t
        simpa only [oneBag, induce, inter_eq_right.mpr hW] using
          (hcost.trans (by linarith : (r + 1) / (1 - η) ≤ (r + 1) / (1 - η) + r + 1))
    have hne : (W \ Z).Nonempty := by
      by_contra hn
      exact hWZ (subset_antisymm
        (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)) hZ)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨B, hZB, hBW, huB, hBcost, hbound⟩ := H.recursive_bag_step hη hr hW hZ hcost hu
    let I := {K // K ∈ (H.induce (W \ B)).components}
    let bd : I → Finset ℕ := fun i => (H.induce W).boundary B i.val
    let child : I → Finset ℕ := fun i => i.val ∪ bd i
    have hgeom (i : I) := H.child_geometry hBW i.property
    have hchild (i : I) : ∃ n, ∃ D : (H.induce (child i)).TreeDecomposition n,
        ∃ root, bd i ⊆ D.bag root ∧
          ∀ t, H.setCoverCost (D.bag t) ≤ (r + 1) / (1 - η) + r + 1 := by
      apply ih ((child i \ bd i).card) ?_ (child i) (bd i)
        ((hgeom i).1.trans hW) subset_union_right (hbound i i.property) rfl
      change ((i.val ∪ (H.induce W).boundary B i.val) \ (H.induce W).boundary B i.val).card < m
      rw [(hgeom i).2.1, ← hm]
      exact H.child_card_lt hZB hu huB i.property
    choose n D root hroot hwidth using hchild
    let ns : Option I → ℕ := fun i => match i with | none => 0 | some i => n i
    let G : ∀ i : Option I, SimpleGraph (Fin (ns i + 1)) := fun i => match i with
      | none => (H.induce W).oneBag.tree
      | some i => (D i).tree
    let bag : ∀ i : Option I, Fin (ns i + 1) → Finset ℕ := fun i => match i with
      | none => fun _ => B
      | some i => (D i).bag
    let roots : ∀ i : Option I, Fin (ns i + 1) := fun i => match i with
      | none => 0
      | some i => root i
    have hsub (i : Option I) (t : Fin (ns i + 1)) : bag i t ⊆ (H.induce W).vertices := by
      cases i with
      | none => exact fun v hv => mem_inter.mpr ⟨hW (hBW hv), hBW hv⟩
      | some i =>
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp ((D i).bag_subset t hv)).1,
          (hgeom i).1 (mem_inter.mp ((D i).bag_subset t hv)).2⟩
    have hbsub (i : I) (t : Fin (n i + 1)) : (D i).bag t ⊆ child i :=
      fun v hv => (mem_inter.mp ((D i).bag_subset t hv)).2
    obtain ⟨k, E, q, hq, hE⟩ := (H.induce W).glue_rooted_bags G
      (by intro i; cases i with
          | none => exact (H.induce W).oneBag.isTree
          | some i => exact (D i).isTree)
      bag roots none hsub (by
        intro e he
        by_cases heB : (H.induce W).edge e ⊆ B
        · exact ⟨none, 0, heB⟩
        · obtain ⟨K, hK, heK⟩ := H.edge_in_child he heB
          let i : I := ⟨K, hK⟩
          obtain ⟨v, hve⟩ := (H.induce W).edge_nonempty e he
          have heC : e ∈ (H.induce (child i)).edges := mem_filter.mpr
            ⟨(mem_filter.mp he).1, v, mem_inter.mpr ⟨(mem_inter.mp hve).1, heK hve⟩⟩
          obtain ⟨t, ht⟩ := (D i).edge_covered e heC
          exact ⟨some i, t, fun v hv => ht (mem_inter.mpr ⟨(mem_inter.mp hv).1, heK hv⟩)⟩) (by
        intro v hv
        by_cases hvB : v ∈ B
        · exact ⟨none, 0, hvB⟩
        · have hvR : v ∈ (H.induce (W \ B)).vertices :=
            mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_sdiff.mpr ⟨(mem_inter.mp hv).2, hvB⟩⟩
          obtain ⟨K, hK, hvK⟩ := (H.induce (W \ B)).exists_component_of_mem hvR
          let i : I := ⟨K,hK⟩
          obtain ⟨t,ht⟩ := (D i).vertex_covered v
            (mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ hvK⟩)
          exact ⟨some i,t,ht⟩) (by
        intro i v a c
        cases i with
        | none =>
          have heq : a = c := by
            apply Subtype.ext
            apply Fin.ext
            have ha := a.val.isLt
            have hc := c.val.isLt
            dsimp [ns] at ha hc
            omega
          exact heq ▸ SimpleGraph.Reachable.refl a
        | some i => exact (D i).running_intersection v ((D i).bag_subset a.val a.property) a c) (by
        intro i t v hv
        cases i with
        | none => exact (mem_inter.mp hv).1
        | some i =>
          apply hroot i
          have hh : v ∈ child i ∩ B := mem_inter.mpr ⟨hbsub i t (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
          rwa [(hgeom i).2.2] at hh) (by
        intro i j hij a c v hv
        cases i with
        | none => exact (mem_inter.mp hv).1
        | some i =>
          cases j with
          | none => exact (mem_inter.mp hv).2
          | some j =>
            by_contra hvB
            have hiC := hbsub i a (mem_inter.mp hv).1
            have hjC := hbsub j c (mem_inter.mp hv).2
            have hiK : v ∈ i.val := (mem_union.mp hiC).resolve_right
              (fun h => hvB ((filter_subset _ _) h))
            have hjK : v ∈ j.val := (mem_union.mp hjC).resolve_right
              (fun h => hvB ((filter_subset _ _) h))
            exact hij (congrArg some (Subtype.ext
              ((H.induce (W \ B)).component_eq_of_mem i.property j.property hiK hjK))))
      H.setCoverCost ((r + 1) / (1 - η) + r + 1) (by
        intro i t
        cases i with
        | none => exact hBcost
        | some i => exact hwidth i t)
    exact ⟨k,E,q,hZB.trans hq,hE⟩

/-- Full restriction preserves decompositions, without identifying inactive edge maps. -/
def TreeDecomposition.ofInduceVertices {H : Hypergraph} {n : ℕ}
    (D : (H.induce H.vertices).TreeDecomposition n) : H.TreeDecomposition n where
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  bag_subset := fun t v hv => (mem_inter.mp (D.bag_subset t hv)).1
  edge_covered := by
    intro e he
    have heq : H.edge e ∩ H.vertices = H.edge e := inter_eq_left.mpr (H.edge_subset e he)
    have he' : e ∈ (H.induce H.vertices).edges :=
      mem_filter.mpr ⟨he, by rw [heq]; exact H.edge_nonempty e he⟩
    obtain ⟨t,ht⟩ := D.edge_covered e he'
    exact ⟨t, by simpa only [induce,heq] using ht⟩
  vertex_covered := fun v hv => D.vertex_covered v (mem_inter.mpr ⟨hv,hv⟩)
  running_intersection := fun v hv => D.running_intersection v (mem_inter.mpr ⟨hv,hv⟩)

theorem recursive_separator_decomposition (H : Hypergraph) {η : ℝ}
    (hη : 0 < η ∧ η < 1) :
    H.fhw ≤ (2 - η) / (1 - η) * (H.sep η + 1) := by
  have hden : 0 < 1 - η := sub_pos.mpr hη.2
  let a := (2 - η) / (1 - η)
  have ha : 0 < a := div_pos (by linarith) hden
  have happrox (r : ℝ) (hr : H.sep η < r) : H.fhw ≤ a * (r + 1) := by
    have hr0 : 0 ≤ r := (H.sep_bounds hη).1.trans hr.le
    obtain ⟨n,D,root,hroot,hD⟩ := H.recursive_rooted_decomposition hη hr H.vertices ∅
      (Subset.refl _) (empty_subset _) (by
        rw [H.setCoverCost_empty]
        exact div_nonneg (by linarith) hden.le)
    have hw : H.fhw ≤ (r + 1) / (1 - η) + r + 1 := by
      apply (H.optimalWidth_le_bagWidth H.setCoverCost
        (fun S _ => H.coverCost_nonneg (indicator S)) D.ofInduceVertices).trans
      refine csSup_le ⟨_,0,rfl⟩ ?_
      rintro s ⟨t,rfl⟩
      exact hD t
    convert hw using 1
    dsimp [a]
    field_simp [ne_of_gt hden]
    ring
  have hlim : H.fhw / a - 1 ≤ H.sep η := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hh : H.fhw / a ≤ r + 1 := (div_le_iff₀ ha).mpr (by
      simpa only [mul_comm] using happrox r hr)
    linarith
  have hh := (div_le_iff₀ ha).mp (show H.fhw / a ≤ H.sep η + 1 by linarith)
  simpa only [mul_comm] using hh

theorem separator_characterization (H : Hypergraph) {η : ℝ}
    (hη : 1 / 2 ≤ η ∧ η < 1) :
    H.sep η ≤ H.fhw ∧ H.fhw ≤ (2 - η) / (1 - η) * (H.sep η + 1) := by
  refine ⟨?_, H.recursive_separator_decomposition ⟨by linarith [hη.1], hη.2⟩⟩
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨W, hW, γ, hγ, rfl⟩)
  · exact H.elementary_width_bounds.2.2
  · apply le_trans ?_ (H.width_hereditary W).2
    refine le_csInf ⟨_, 0, (H.induce W).oneBag, rfl⟩ ?_
    rintro r ⟨n, D, rfl⟩
    obtain ⟨t, ht⟩ := (H.induce W).balanced_bag hγ D
    have htη : (H.induce W).IntegralBalanced γ η (D.bag t) := by
      refine ⟨ht.1, ?_⟩
      intro K hK
      exact (ht.2 K hK).trans (mul_le_mul_of_nonneg_right hη.1 hγ.2.le)
    have hopt : (H.induce W).integralOptimum η γ ≤ (H.induce W).setCoverCost (D.bag t) := by
      refine csInf_le ⟨0, ?_⟩ ⟨D.bag t, htη, rfl⟩
      rintro r ⟨S, hS, rfl⟩
      exact (H.induce W).coverCost_nonneg (indicator S)
    exact hopt.trans (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩)

/-- The finitely many path supports relevant to an edge-to-edge distance, together
with the constant-one option implementing truncation. -/
def separatorPathOptions (H : Hypergraph) (e f : ℕ) : Finset (Option (Finset ℕ)) :=
  insert none ((H.vertices.powerset.filter (fun S =>
    ∃ u ∈ H.edge e, ∃ v ∈ H.edge f, ∃ p : H.primal.Walk u v,
      p.IsPath ∧ p.support.toFinset = S)).image some)

def pathOptionCost (o : Option (Finset ℕ)) (x : ℕ → ℝ) : ℝ :=
  o.elim 1 (fun S => ∑ v ∈ S, x v)

def finiteEdgeDistance (H : Hypergraph) (e f : ℕ) (x : ℕ → ℝ) : ℝ :=
  (H.separatorPathOptions e f).inf' (by simp [separatorPathOptions]) (fun o => pathOptionCost o x)

theorem vertexDistance_nonneg (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) {u v : ℕ} (hu : u ∈ H.vertices) :
    0 ≤ H.vertexDistance x u v := by
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · norm_num
  · exact sum_nonneg (fun z hz => hx z (H.walk_vertices p hu z (List.mem_toFinset.mp hz)))

theorem vertexDistance_le_option (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) {u v : ℕ} (hu : u ∈ H.vertices)
    {r : ℝ} (hr : r ∈ insert 1 {r | ∃ p : H.primal.Walk u v,
      p.IsPath ∧ r = ∑ z ∈ p.support.toFinset, x z}) : H.vertexDistance x u v ≤ r := by
  refine csInf_le ⟨0, ?_⟩ hr
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · norm_num
  · exact sum_nonneg (fun z hz => hx z (H.walk_vertices p hu z (List.mem_toFinset.mp hz)))

theorem edgeDistance_eq_finite (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) {e f : ℕ} (he : e ∈ H.edges) (hf : f ∈ H.edges) :
    H.edgeDistance x e f = H.finiteEdgeDistance e f x := by
  have hne : {r | ∃ u ∈ H.edge e, ∃ v ∈ H.edge f, r = H.vertexDistance x u v}.Nonempty := by
    obtain ⟨u, hu⟩ := H.edge_nonempty e he
    obtain ⟨v, hv⟩ := H.edge_nonempty f hf
    exact ⟨_, u, hu, v, hv, rfl⟩
  have hb : BddBelow {r | ∃ u ∈ H.edge e, ∃ v ∈ H.edge f, r = H.vertexDistance x u v} := by
    refine ⟨0, ?_⟩
    rintro r ⟨u, hu, v, hv, rfl⟩
    exact H.vertexDistance_nonneg hx (H.edge_subset e he hu)
  have hop {u v : ℕ} (hu : u ∈ H.edge e) (hv : v ∈ H.edge f)
      (p : H.primal.Walk u v) (hp : p.IsPath) :
      some p.support.toFinset ∈ H.separatorPathOptions e f := by
    apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨p.support.toFinset, mem_filter.mpr ⟨mem_powerset.mpr ?_, u, hu, v, hv, p, hp, rfl⟩, rfl⟩
    intro z hz
    exact H.walk_vertices p (H.edge_subset e he hu) z (List.mem_toFinset.mp hz)
  apply le_antisymm
  · apply Finset.le_inf'
    intro o ho
    cases o with
    | none =>
      obtain ⟨u, hu⟩ := H.edge_nonempty e he
      obtain ⟨v, hv⟩ := H.edge_nonempty f hf
      exact (csInf_le hb ⟨u, hu, v, hv, rfl⟩).trans
        (H.vertexDistance_le_option hx (H.edge_subset e he hu) (Set.mem_insert 1 _))
    | some S =>
      have hh : ∃ u ∈ H.edge e, ∃ v ∈ H.edge f, ∃ p : H.primal.Walk u v,
          p.IsPath ∧ p.support.toFinset = S := by
        simp only [separatorPathOptions, mem_insert, Option.some_ne_none, false_or, mem_image, Option.some.injEq, exists_eq_right, mem_filter, mem_powerset] at ho
        exact ho.2
      obtain ⟨u, hu, v, hv, p, hp, rfl⟩ := hh
      exact (csInf_le hb ⟨u, hu, v, hv, rfl⟩).trans
        (H.vertexDistance_le_option hx (H.edge_subset e he hu) (Set.mem_insert_of_mem 1 ⟨p, hp, rfl⟩))
  · refine le_csInf hne ?_
    rintro r ⟨u, hu, v, hv, rfl⟩
    refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
    rintro r (rfl | ⟨p, hp, rfl⟩)
    · exact Finset.inf'_le (fun o => pathOptionCost o x) (mem_insert_self none _)
    · exact Finset.inf'_le _ (hop hu hv p hp)

theorem continuous_finiteEdgeDistance (H : Hypergraph) (e f : ℕ) :
    Continuous (H.finiteEdgeDistance e f) := by
  apply Continuous.finset_inf'_apply
  intro o ho
  cases o with
  | none => exact continuous_const
  | some S => exact continuous_finsetSum S (fun v _ => continuous_apply v)

theorem concave_finiteEdgeDistance (H : Hypergraph) (e f : ℕ) :
    ConcaveOn ℝ Set.univ (H.finiteEdgeDistance e f) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  apply Finset.le_inf'
  intro o ho
  have hxle := Finset.inf'_le (fun o => pathOptionCost o x) ho
  have hyle := Finset.inf'_le (fun o => pathOptionCost o y) ho
  have hc : pathOptionCost o (a • x + b • y) =
      a * pathOptionCost o x + b * pathOptionCost o y := by
    cases o with
    | none => simpa [pathOptionCost] using hab.symm
    | some S => simp [pathOptionCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
  change a * H.finiteEdgeDistance e f x + b * H.finiteEdgeDistance e f y ≤ _
  rw [hc]
  exact add_le_add (mul_le_mul_of_nonneg_left hxle ha) (mul_le_mul_of_nonneg_left hyle hb)

/-- We bound the unused ambient coordinates too, to work in a compact product cube. -/
def separatorCube (H : Hypergraph) (γ : ℕ → ℝ) (θ : ℝ) : Set (ℕ → ℝ) :=
  Set.Icc 0 1 ∩ {x | ∀ e ∈ H.edges,
    (1 - θ) * (∑ f ∈ H.edges, γ f) ≤ ∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f x}

def modularCube (H : Hypergraph) : Set (ℕ → ℝ) :=
  Set.Icc 0 1 ∩ {w | ∀ e ∈ H.edges, ∑ v ∈ H.edge e, w v ≤ 1}

theorem mem_separatorCube (H : Hypergraph) {γ x : ℕ → ℝ} {θ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℕ → ℝ) 1) :
    x ∈ H.separatorCube γ θ ↔ H.FractionalBalanced γ θ x := by
  have hn : ∀ v ∈ H.vertices, 0 ≤ x v := fun v _ => hx.1 v
  have heq (e : ℕ) (he : e ∈ H.edges) :
      (∑ f ∈ H.edges, γ f * H.edgeDistance x e f) =
        ∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f x := by
    apply sum_congr rfl
    intro f hf
    rw [H.edgeDistance_eq_finite hn he hf]
  constructor
  · intro h
    exact ⟨fun v _ => ⟨hx.1 v, hx.2 v⟩, fun e he => (heq e he).symm ▸ h.2 e he⟩
  · intro h
    exact ⟨hx, fun e he => heq e he ▸ h.2 e he⟩

theorem compact_separatorCube (H : Hypergraph) (γ : ℕ → ℝ) (θ : ℝ) :
    IsCompact (H.separatorCube γ θ) := by
  apply isCompact_Icc.inter_right
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro e
  apply isClosed_iInter
  intro he
  apply isClosed_le continuous_const
  exact continuous_finsetSum _ (fun f _ => continuous_const.mul (H.continuous_finiteEdgeDistance e f))

theorem convex_separatorCube (H : Hypergraph) {γ : ℕ → ℝ}
    (hγ : ∀ e ∈ H.edges, 0 ≤ γ e) (θ : ℝ) : Convex ℝ (H.separatorCube γ θ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc (0 : ℕ → ℝ) 1 hx.1 hy.1 ha hb hab, ?_⟩
  intro e he
  have hc : a * (∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f x) +
      b * (∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f y) ≤
      ∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f (a • x + b • y) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro f hf
    have hd := (H.concave_finiteEdgeDistance e f).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hh := mul_le_mul_of_nonneg_left hd (hγ f hf)
    dsimp [smul_eq_mul] at hh
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (hx.2 e he) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 e he) hb
  have hh := (add_le_add h1 h2).trans hc
  rwa [← add_mul, hab, one_mul] at hh

theorem compact_modularCube (H : Hypergraph) : IsCompact H.modularCube := by
  apply isCompact_Icc.inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_le (continuous_finsetSum _ (fun v _ => continuous_apply v)) continuous_const

theorem convex_modularCube (H : Hypergraph) : Convex ℝ H.modularCube := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc (0 : ℕ → ℝ) 1 hx.1 hy.1 ha hb hab, ?_⟩
  intro e he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hx.2 e he) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 e he) hb
  nlinarith

theorem finiteEdgeDistance_congr (H : Hypergraph) (e f : ℕ) {x y : ℕ → ℝ}
    (hxy : ∀ v ∈ H.vertices, x v = y v) : H.finiteEdgeDistance e f x = H.finiteEdgeDistance e f y := by
  apply Finset.inf'_congr _ rfl
  intro o ho
  cases o with
  | none => rfl
  | some S =>
    have hS : S ⊆ H.vertices := by
      simp only [separatorPathOptions, mem_insert, Option.some_ne_none, false_or,
        mem_image, Option.some.injEq, exists_eq_right, mem_filter, mem_powerset] at ho
      exact ho.1
    exact sum_congr rfl (fun v hv => hxy v (hS hv))

/-- Zero extension on ambient coordinates preserves all separator constraints. -/
theorem separator_restrict (H : Hypergraph) {γ x : ℕ → ℝ} {θ : ℝ}
    (hx : H.FractionalBalanced γ θ x) :
    (fun v => if v ∈ H.vertices then x v else 0) ∈ H.separatorCube γ θ := by
  let y : ℕ → ℝ := fun v => if v ∈ H.vertices then x v else 0
  have hy : y ∈ Set.Icc (0 : ℕ → ℝ) 1 := by
    constructor <;> intro v <;> dsimp [y] <;> split_ifs with hv
    · exact (hx.1 v hv).1
    · norm_num
    · exact (hx.1 v hv).2
    · norm_num
  refine ⟨hy, ?_⟩
  intro e he
  have heq : (∑ f ∈ H.edges, γ f * H.finiteEdgeDistance e f y) =
      ∑ f ∈ H.edges, γ f * H.edgeDistance x e f := by
    apply sum_congr rfl
    intro f hf
    rw [H.edgeDistance_eq_finite (fun v hv => (hx.1 v hv).1) he hf,
      H.finiteEdgeDistance_congr e f (x := y) (y := x) (by intro v hv; simp [y, hv])]
  exact heq.symm ▸ hx.2 e he

theorem modular_restrict (H : Hypergraph) {w : ℕ → ℝ} (hw : H.ModularWeight w) :
    (fun v => if v ∈ H.vertices then w v else 0) ∈ H.modularCube := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v; dsimp; split_ifs; exact hw.1 v; exact le_rfl
  · intro v; dsimp; split_ifs with hv
    · exact H.modularWeight_vertex_le_one hw hv
    · norm_num
  · intro e he
    convert hw.2 e he using 1
    apply sum_congr rfl
    intro v hv
    exact if_pos (H.edge_subset e he hv)

theorem fractional_cover_minimax (H : Hypergraph) {γ : ℕ → ℝ}
    (hγ : H.EdgeWeight γ) {θ : ℝ} (hθ : 0 < θ ∧ θ < 1) :
    ∃ w, H.ModularWeight w ∧ ∀ x, H.FractionalBalanced γ θ x →
      H.beta θ γ ≤ ∑ v ∈ H.vertices, w v * x v := by
  let X := H.separatorCube γ θ
  let W := H.modularCube
  let f : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun x w => ∑ v ∈ H.vertices, w v * x v
  have neX : X.Nonempty := ⟨_, H.separator_restrict (H.full_fractional_separator hγ hθ).1⟩
  have neW : W.Nonempty := ⟨0, by simp [W, modularCube]⟩
  have cX : Convex ℝ X := H.convex_separatorCube (fun e he => (hγ.1 e he).1) θ
  have cW : Convex ℝ W := H.convex_modularCube
  have contX (w : ℕ → ℝ) : Continuous (fun x => f x w) :=
    continuous_finsetSum _ (fun v _ => continuous_const.mul (continuous_apply v))
  have contW (x : ℕ → ℝ) : Continuous (f x) :=
    continuous_finsetSum _ (fun v _ => (continuous_apply v).mul continuous_const)
  have linX (w x y : ℕ → ℝ) (a b : ℝ) : f (a • x + b • y) w = a * f x w + b * f y w := by
    simp [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  have linW (x w z : ℕ → ℝ) (a b : ℝ) : f x (a • w + b • z) = a * f x w + b * f x z := by
    simp [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have cv (w : ℕ → ℝ) : ConvexOn ℝ X (fun x => f x w) := by
    refine ⟨cX, ?_⟩
    intro x hx y hy a b ha hb hab
    exact (linX w x y a b).le
  have cc (x : ℕ → ℝ) : ConcaveOn ℝ W (f x) := by
    refine ⟨cW, ?_⟩
    intro w hw z hz a b ha hb hab
    exact (linW x w z a b).ge
  obtain ⟨x0, hx0, w0, hw0, hsaddle⟩ := Sion.exists_isSaddlePointOn
    neX cX (H.compact_separatorCube γ θ)
    (fun w _ => (contX w).continuousOn.lowerSemicontinuousOn)
    (fun w _ => (cv w).quasiconvexOn)
    cW neW H.compact_modularCube
    (fun x _ => (contW x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (cc x).quasiconcaveOn)
  have hx0bal : H.FractionalBalanced γ θ x0 := (H.mem_separatorCube hx0.1).mp hx0
  obtain ⟨w, hw, hdual, _⟩ := H.cover_duality hx0bal.1
  have hbeta : H.beta θ γ ≤ H.coverCost x0 := by
    refine csInf_le ⟨0, ?_⟩ ⟨x0, hx0bal, rfl⟩
    rintro r ⟨x, hx, rfl⟩
    exact H.coverCost_nonneg x
  refine ⟨w0, ⟨fun v => hw0.1.1 v, hw0.2⟩, ?_⟩
  intro x hx
  have hs := hsaddle _ (H.separator_restrict hx) _ (H.modular_restrict hw)
  have hleft : f x0 (fun v => if v ∈ H.vertices then w v else 0) = H.coverCost x0 := by
    rw [hdual]
    exact sum_congr rfl (fun v hv => by simp [hv])
  have hright : f (fun v => if v ∈ H.vertices then x v else 0) w0 =
      ∑ v ∈ H.vertices, w0 v * x v := by
    exact sum_congr rfl (fun v hv => by simp [hv])
  rw [hleft, hright] at hs
  exact hbeta.trans hs


theorem beta_le_adw (H : Hypergraph) {γ : ℕ → ℝ} (hγ : H.EdgeWeight γ)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ ∧ θ < 1) : H.beta θ γ ≤ H.adw := by
  have hθ' : 0 < θ ∧ θ < 1 := ⟨by linarith [hθ.1], hθ.2⟩
  obtain ⟨w, hw, hminimax⟩ := H.fractional_cover_minimax hγ hθ'
  apply le_trans ?_ (H.optimal_modular_le_adw hw)
  refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
  rintro r ⟨n, D, rfl⟩
  obtain ⟨t, ht⟩ := H.balanced_bag hγ D
  have htθ : H.IntegralBalanced γ θ (D.bag t) := by
    refine ⟨ht.1, ?_⟩
    intro K hK
    exact (ht.2 K hK).trans (mul_le_mul_of_nonneg_right hθ.1 hγ.2.le)
  have hfrac := (H.indicator_equivalence hγ hθ' (D.bag_subset t)).mpr htθ
  have hdot := hminimax (indicator (D.bag t)) hfrac
  have hsum : (∑ v ∈ H.vertices, w v * indicator (D.bag t) v) =
      modularValue w (D.bag t) := by
    simp only [indicator, mul_ite, mul_one, mul_zero, ← sum_filter, modularValue]
    congr 1
    ext v
    simp only [mem_filter]
    exact ⟨And.right, fun hv => ⟨D.bag_subset t hv, hv⟩⟩
  rw [hsum] at hdot
  exact hdot.trans (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩)

theorem fractional_separators_le_adw (H : Hypergraph) {θ : ℝ}
    (hθ : 1 / 2 ≤ θ ∧ θ < 1) : H.fsep θ ≤ H.adw := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨W, hW, γ, hγ, rfl⟩)
  · exact H.elementary_width_bounds.1
  · exact ((H.induce W).beta_le_adw hγ hθ).trans (H.width_hereditary W).1

theorem rounding_structural_bound (d a : ℕ) :
    min (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ)) + 1 ≤
      9 * (1 + min (d : ℝ) (Real.log (2 + (a : ℝ)))) := by
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ Real.log (2 + (a : ℝ)) := Real.log_nonneg (by linarith)
  have hal : Real.log (a : ℝ) ≤ Real.log (2 + (a : ℝ)) := by
    by_cases h : a = 0
    · simpa [h] using hl
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by linarith)
  rcases le_total (d : ℝ) (Real.log (2 + (a : ℝ))) with h | h
  · rw [min_eq_left h]
    have := min_le_right (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ))
    have : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith [min_le_right (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ))]
  · rw [min_eq_right h]
    linarith [min_le_left (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ))]

theorem rounding_cost_bound {q : ℝ} (hq : 0 ≤ q) :
    ((44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
      (1 - (1 / 2 : ℝ))) * q ≤
      (120 / Real.log 2) * (q + 1) * Real.log (2 + q) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log (2 + q) := Real.log_pos (by linarith)
  have hlow : Real.log 2 ≤ Real.log (2 + q) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog : Real.log (q / (1 - (1 / 2 : ℝ))) ≤
      Real.log 2 + Real.log (2 + q) := by
    by_cases hq0 : q = 0
    · simp only [hq0, zero_div, Real.log_zero, add_zero]
      positivity
    · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      calc
        Real.log (q / (1 - (1 / 2 : ℝ))) ≤ Real.log (2 * (2 + q)) :=
          Real.log_le_log (by positivity) (by norm_num; linarith)
        _ = _ := Real.log_mul (by norm_num) (by linarith)
  have hb : (44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
      (1 - (1 / 2 : ℝ)) ≤ (120 / Real.log 2) * Real.log (2 + q) := by
    norm_num at hlog ⊢
    field_simp at hlog ⊢
    nlinarith
  calc
    _ ≤ ((120 / Real.log 2) * Real.log (2 + q)) * q := mul_le_mul_of_nonneg_right hb hq
    _ ≤ ((120 / Real.log 2) * Real.log (2 + q)) * (q + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    _ = _ := by ring

/-- The regularized rounding bound for every fractional half-balanced separator.
If the empty separator is already balanced, its cover cost is zero.
Otherwise the supplied rounding theorem applies with `φ = 1 / 2`. -/
theorem balanced_separator_rounding (rounding : BalancedRounding) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (H : Hypergraph) (γ x : ℕ → ℝ), H.EdgeWeight γ →
    H.FractionalBalanced γ (1 / 2) x →
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralBalanced γ (5 / 6) S ∧
      H.setCoverCost S ≤ C₀ *
        (1 + min (H.degeneracy : ℝ)
          (Real.log (2 + ((H.induce (H.vertices.filter (fun v => x v ≠ 0))).independenceNumber : ℝ)))) *
        (H.coverCost x + 1) * Real.log (2 + H.coverCost x) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨9 * (120 / Real.log 2), by positivity, ?_⟩
  intro H γ x hγ hx
  let a := (H.induce (H.vertices.filter (fun v => x v ≠ 0))).independenceNumber
  let d := H.degeneracy
  let q := H.coverCost x
  have hq : 0 ≤ q := H.coverCost_nonneg x
  have hl : 0 ≤ Real.log (2 + q) := Real.log_nonneg (by linarith)
  have hfactor : 0 ≤ 1 + min (d : ℝ) (Real.log (2 + (a : ℝ))) := by
    have : 0 ≤ Real.log (2 + (a : ℝ)) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) a; linarith)
    positivity
  by_cases hempty : H.IntegralBalanced γ (5 / 6) ∅
  · refine ⟨∅, empty_subset _, hempty, ?_⟩
    have hc : H.setCoverCost ∅ ≤ 0 := by
      have hh : H.Cover (indicator ∅) (fun _ => 0) := by
        constructor
        · intros; norm_num
        · intros; simp [indicator]
      simpa [setCoverCost] using H.coverCost_le hh
    apply hc.trans
    change 0 ≤ (9 * (120 / Real.log 2)) *
      (1 + min (d : ℝ) (Real.log (2 + (a : ℝ)))) * (q + 1) * Real.log (2 + q)
    positivity
  · have hn : ¬ H.IntegralBalanced γ
        ((1 + 3 * (1 / 2 : ℝ)) / (2 + 2 * (1 / 2 : ℝ))) ∅ := by
      norm_num
      exact hempty
    obtain ⟨S, hS, hbal, hcost⟩ := rounding H γ x (1 / 2)
      (by norm_num) hγ.1 hx hn
    refine ⟨S, hS, by norm_num at hbal; exact hbal, ?_⟩
    have ha : 0 ≤ Real.log (a : ℝ) := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0)
    have hA : 0 ≤ min (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ)) + 1 := by
      positivity
    have hB : 0 ≤ (120 / Real.log 2) * (q + 1) * Real.log (2 + q) := by positivity
    calc
      H.setCoverCost S ≤ _ := hcost
      _ = (min (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ)) + 1) *
          (((44 + 8 * (Real.log (q / (1 - (1 / 2 : ℝ))) / Real.log 2)) /
            (1 - (1 / 2 : ℝ))) * q) := by dsimp [a, d, q]; ring
      _ ≤ (min (8 + 4 * Real.log (a : ℝ)) (6 * (d : ℝ)) + 1) *
          ((120 / Real.log 2) * (q + 1) * Real.log (2 + q)) :=
        mul_le_mul_of_nonneg_left (rounding_cost_bound hq) hA
      _ ≤ (9 * (1 + min (d : ℝ) (Real.log (2 + (a : ℝ))))) *
          ((120 / Real.log 2) * (q + 1) * Real.log (2 + q)) :=
        mul_le_mul_of_nonneg_right (rounding_structural_bound d a) hB
      _ = _ := by dsimp [a, d, q]; ring


theorem width_scale_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (a + 1) * Real.log (2 + a) ≤ (b + 1) * Real.log (2 + b) := by
  exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
    (Real.log_nonneg (by linarith)) (by linarith)

/-- Pass to the optimum by continuity; attainment is not required. -/
theorem scale_infimum {A : Set ℝ} (hne : A.Nonempty) (hA : ∀ r ∈ A, 0 ≤ r)
    {c : ℝ} (hc : 0 ≤ c) :
    c * (sInf A + 1) * Real.log (2 + sInf A) =
      sInf ((fun r => c * (r + 1) * Real.log (2 + r)) '' A) := by
  have hinf : 0 ≤ sInf A := le_csInf hne hA
  have hlog : ContinuousAt (fun r : ℝ => Real.log (2 + r)) (sInf A) :=
    (continuousAt_const.add continuousAt_id).log (by change 2 + sInf A ≠ 0; linarith)
  have hcont : ContinuousAt (fun r : ℝ => c * (r + 1) * Real.log (2 + r)) (sInf A) :=
    (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).mul hlog
  apply MonotoneOn.map_csInf_of_continuousWithinAt hcont.continuousWithinAt ?_ hne ⟨0, hA⟩
  intro a ha b hb hab
  convert mul_le_mul_of_nonneg_left (width_scale_mono (hA a ha) hab) hc using 1 <;> ring

theorem round_hereditary (rounding : BalancedRounding) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ H : Hypergraph,
    H.Connected → H.sep (5 / 6) ≤ C₁ * H.structuralFactor *
      (H.fsep (1 / 2) + 1) * Real.log (2 + H.fsep (1 / 2)) := by
  obtain ⟨C₀, hC₀, hround⟩ := balanced_separator_rounding rounding
  refine ⟨C₀, hC₀, ?_⟩
  intro H _hH
  have hf0 : 0 ≤ H.fsep (1 / 2) := Real.sSup_nonneg' ⟨0, Set.mem_insert _ _, le_rfl⟩
  have hl0 : 0 ≤ H.structuralFactor := by
    apply add_nonneg zero_le_one
    exact le_min (Nat.cast_nonneg _) (Real.log_nonneg (by
      have := Nat.cast_nonneg (α := ℝ) H.independenceNumber; linarith))
  have hcoeff : 0 ≤ C₀ * H.structuralFactor := mul_nonneg hC₀.le hl0
  have hlog0 : 0 ≤ Real.log (2 + H.fsep (1 / 2)) := Real.log_nonneg (by linarith)
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨W, hW, γ, hγ, rfl⟩)
  · positivity
  · let J := H.induce W
    let A : Set ℝ := {r | ∃ x, J.FractionalBalanced γ (1 / 2) x ∧ r = J.coverCost x}
    have hfull := J.full_fractional_separator hγ (θ := 1 / 2) (by norm_num)
    have hne : A.Nonempty := ⟨_, indicator J.vertices, hfull.1, rfl⟩
    have hA : ∀ a ∈ A, 0 ≤ a := by
      rintro a ⟨x, hx, rfl⟩
      exact J.coverCost_nonneg x
    have hinst : J.integralOptimum (5 / 6) γ ≤
        C₀ * H.structuralFactor * (J.beta (1 / 2) γ + 1) * Real.log (2 + J.beta (1 / 2) γ) := by
      change _ ≤ (C₀ * H.structuralFactor) * (sInf A + 1) * Real.log (2 + sInf A)
      rw [scale_infimum hne hA hcoeff]
      refine le_csInf (hne.image _) ?_
      rintro r ⟨a, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨S, hS, hbal, hcost⟩ := hround J γ x hγ hx
      have hopt : J.integralOptimum (5 / 6) γ ≤ J.setCoverCost S := by
        refine csInf_le ⟨0, ?_⟩ ⟨S, hbal, rfl⟩
        rintro r ⟨T, hT, rfl⟩
        exact J.coverCost_nonneg (indicator T)
      have hdeg : (J.degeneracy : ℝ) ≤ H.degeneracy := by
        exact_mod_cast (H.structure_hereditary W).1
      have halpha : (J.induce (J.vertices.filter (fun v => x v ≠ 0))).independenceNumber ≤
          H.independenceNumber :=
        (J.structure_hereditary _).2.trans (H.structure_hereditary W).2
      have hfactor : 1 + min (J.degeneracy : ℝ)
          (Real.log (2 + ((J.induce (J.vertices.filter (fun v => x v ≠ 0))).independenceNumber : ℝ))) ≤
          H.structuralFactor := by
        unfold structuralFactor
        apply add_le_add le_rfl
        apply min_le_min hdeg
        apply Real.log_le_log (by positivity)
        exact_mod_cast (Nat.add_le_add_left halpha 2)
      have hx0 := J.coverCost_nonneg x
      have hxl : 0 ≤ Real.log (2 + J.coverCost x) := Real.log_nonneg (by linarith)
      exact hopt.trans (hcost.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC₀.le) (by linarith)) hxl))
    apply hinst.trans
    have hb0 := (J.beta_bounds hγ (θ := 1 / 2) (by norm_num)).1
    have hb := H.beta_le_fsep hW hγ (θ := 1 / 2) (by norm_num)
    convert mul_le_mul_of_nonneg_left (width_scale_mono hb0 hb) hcoeff using 1 <;> ring

theorem connected_width_comparison (rounding : BalancedRounding) : ∃ C : ℝ, 0 < C ∧ ∀ H : Hypergraph,
    H.Connected → H.fhw ≤ C * H.structuralFactor *
      (H.adw + 1) * Real.log (2 + H.adw) := by
  obtain ⟨C₁, hC₁, hround⟩ := round_hereditary rounding
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨7 * (C₁ + (Real.log 2)⁻¹), by positivity, ?_⟩
  intro H hH
  have ha := (H.elementary_width_bounds).1
  have hl : 1 ≤ H.structuralFactor := by
    unfold structuralFactor
    have hn : (0 : ℝ) ≤ H.degeneracy := Nat.cast_nonneg _
    have hlog : 0 ≤ Real.log (2 + (H.independenceNumber : ℝ)) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) H.independenceNumber; linarith)
    have := le_min hn hlog
    linarith
  have hf : 0 ≤ H.fsep (1 / 2) :=
    Real.sSup_nonneg' ⟨0, Set.mem_insert _ _, le_rfl⟩
  have hscale := width_scale_mono hf (H.fractional_separators_le_adw (by norm_num))
  have hs : H.sep (5 / 6) ≤ C₁ * H.structuralFactor *
      ((H.adw + 1) * Real.log (2 + H.adw)) := by
    refine (hround H hH).trans ?_
    convert mul_le_mul_of_nonneg_left hscale (mul_nonneg hC₁.le (by linarith : 0 ≤ H.structuralFactor)) using 1 <;> ring
  have ht : Real.log 2 ≤ H.structuralFactor *
      ((H.adw + 1) * Real.log (2 + H.adw)) := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 + H.adw)
    have hprod : 1 ≤ H.structuralFactor * (H.adw + 1) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ H.structuralFactor) ha]
    calc
      Real.log 2 ≤ Real.log (2 + H.adw) := hlog
      _ ≤ (H.structuralFactor * (H.adw + 1)) * Real.log (2 + H.adw) :=
        le_mul_of_one_le_left (hlog2.le.trans hlog) hprod
      _ = _ := by ring
  have habs : 1 ≤ (Real.log 2)⁻¹ * (H.structuralFactor *
      ((H.adw + 1) * Real.log (2 + H.adw))) := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hlog2).mpr (by simpa using ht)
  have hc := H.recursive_separator_decomposition (η := 5 / 6) (by norm_num)
  norm_num at hc
  calc
    H.fhw ≤ 7 * (H.sep (5 / 6) + 1) := hc
    _ ≤ 7 * (C₁ * H.structuralFactor * ((H.adw + 1) * Real.log (2 + H.adw)) +
        (Real.log 2)⁻¹ * (H.structuralFactor * ((H.adw + 1) * Real.log (2 + H.adw)))) := by linarith
    _ = _ := by ring

/-- The regularized comparison used to derive the manuscript statement. -/
theorem regularized_main_width_comparison (rounding : BalancedRounding) : ∃ C : ℝ, 0 < C ∧ ∀ H : Hypergraph,
    H.fhw ≤ C * H.componentFactor * (H.adw + 1) * Real.log (2 + H.adw) := by
  obtain ⟨C, hC, hconnected⟩ := connected_width_comparison rounding
  refine ⟨C, hC, ?_⟩
  intro H
  have ha := H.elementary_width_bounds.1
  have hl : 0 ≤ H.componentFactor := by have := H.componentFactor_ge_one; linarith
  have hlog : 0 ≤ Real.log (2 + H.adw) := Real.log_nonneg (by linarith)
  rw [H.component_reduction.1]
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨K, hK, rfl⟩)
  · positivity
  · have hak := (H.induce K).elementary_width_bounds.1
    have hscale := width_scale_mono hak (H.width_hereditary K).1
    have hfactor := H.component_factor_le_componentFactor hK
    calc
      (H.induce K).fhw ≤ C * (H.induce K).structuralFactor *
          (((H.induce K).adw + 1) * Real.log (2 + (H.induce K).adw)) := by
        convert hconnected (H.induce K) (H.component_connected hK) using 1 <;> ring
      _ ≤ C * H.componentFactor * ((H.adw + 1) * Real.log (2 + H.adw)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfactor hC.le) hscale
          (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (mul_nonneg hC.le hl)
      _ = _ := by ring

/-- Auxiliary reverse comparison for the internal componentwise factor. -/
theorem quantitative_reverse_comparison (rounding : BalancedRounding) : ∃ c : ℝ, 0 < c ∧ ∀ H : Hypergraph,
    H.adw + 1 ≤ H.subw + 1 ∧
    c * (H.fhw / (H.componentFactor * Real.log (2 + H.fhw))) ≤ H.adw + 1 := by
  obtain ⟨C, hC, hmain⟩ := regularized_main_width_comparison rounding
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro H
  have hh := H.width_hierarchy
  have ha := H.elementary_width_bounds.1
  have hf := H.elementary_width_bounds.2.2
  have hl : 0 < H.componentFactor := lt_of_lt_of_le (by norm_num) H.componentFactor_ge_one
  have hlog : 0 < Real.log (2 + H.fhw) := Real.log_pos (by linarith)
  have hlogs : Real.log (2 + H.adw) ≤ Real.log (2 + H.fhw) :=
    Real.log_le_log (by linarith) (by linarith [hh.1.trans hh.2])
  have hm : H.fhw ≤ C * H.componentFactor * (H.adw + 1) * Real.log (2 + H.fhw) :=
    (hmain H).trans (mul_le_mul_of_nonneg_left hlogs (by positivity))
  refine ⟨by linarith [hh.1], ?_⟩
  calc
    C⁻¹ * (H.fhw / (H.componentFactor * Real.log (2 + H.fhw))) =
        H.fhw / (C * (H.componentFactor * Real.log (2 + H.fhw))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ H.adw + 1 := (div_le_iff₀ (mul_pos hC (mul_pos hl hlog))).mpr (by nlinarith [hm])

/-- The former combined statement, retained with its internal componentwise factor. -/
theorem regularized_width_comparisons (rounding : BalancedRounding) :
    (∃ C : ℝ, 0 < C ∧ ∀ H : Hypergraph,
      H.fhw ≤ C * H.componentFactor * (H.adw + 1) * Real.log (2 + H.adw)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ H : Hypergraph,
      H.adw + 1 ≤ H.subw + 1 ∧
      c * (H.fhw / (H.componentFactor * Real.log (2 + H.fhw))) ≤ H.adw + 1) := by
  exact ⟨regularized_main_width_comparison rounding, quantitative_reverse_comparison rounding⟩

theorem degeneracy_ge_one (H : Hypergraph) (hne : H.vertices.Nonempty) :
    1 ≤ H.degeneracy := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨e, he, hve⟩ := H.no_isolated v hv
  have hd : ∀ S ⊆ H.incidenceVertices, S.Nonempty →
      ∃ z ∈ S, (S.filter (H.incidence.Adj z)).card ≤ H.degeneracy := by
    refine csInf_mem (s := {d : ℕ | ∀ S ⊆ H.incidenceVertices, S.Nonempty →
      ∃ z ∈ S, (S.filter (H.incidence.Adj z)).card ≤ d}) ?_
    refine ⟨H.incidenceVertices.card, ?_⟩
    intro S hS hS'
    obtain ⟨z, hz⟩ := hS'
    exact ⟨z, hz, (card_filter_le _ _).trans (card_le_card hS)⟩
  have hsub : {Sum.inl v, Sum.inr e} ⊆ H.incidenceVertices := by
    simp [insert_subset_iff, singleton_subset_iff, incidenceVertices, hv, he]
  obtain ⟨z, hz, hdeg⟩ := hd _ hsub (by simp)
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · have h1 : H.incidence.Adj (Sum.inl v) (Sum.inr e) := ⟨he, hve⟩
    have h2 : ¬ H.incidence.Adj (Sum.inl v) (Sum.inl v) := H.incidence.loopless.irrefl _
    rw [filter_insert, filter_singleton, if_neg h2, if_pos h1] at hdeg
    simpa using hdeg
  · have h1 : H.incidence.Adj (Sum.inr e) (Sum.inl v) := ⟨he, hve⟩
    have h2 : ¬ H.incidence.Adj (Sum.inr e) (Sum.inr e) := H.incidence.loopless.irrefl _
    rw [filter_insert, filter_singleton, if_pos h1, if_neg h2] at hdeg
    simpa using hdeg

theorem independenceNumber_ge_one (H : Hypergraph) (hne : H.vertices.Nonempty) :
    1 ≤ H.independenceNumber := by
  obtain ⟨v, hv⟩ := hne
  have hmem : {v} ∈ H.vertices.powerset.filter H.independent := by
    simp [independent, hv]
  have hh := Finset.le_sup (f := Finset.card) hmem
  simpa [independenceNumber] using hh

theorem lambda_ge_one (H : Hypergraph) (hne : H.vertices.Nonempty) :
    1 ≤ H.lambda := by
  exact le_min (by exact_mod_cast H.degeneracy_ge_one hne) (le_max_left _ _)

theorem structuralFactor_le_lambda (H : Hypergraph) (hne : H.vertices.Nonempty) :
    H.structuralFactor ≤ 4 * H.lambda := by
  have ha : (1 : ℝ) ≤ H.independenceNumber := by
    exact_mod_cast H.independenceNumber_ge_one hne
  have hd : (1 : ℝ) ≤ H.degeneracy := by exact_mod_cast H.degeneracy_ge_one hne
  let L := max 1 (Real.log (H.independenceNumber : ℝ) / Real.log 2)
  have hL : 1 ≤ L := le_max_left _ _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3le : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog : Real.log (H.independenceNumber : ℝ) ≤ L := by
    have hh : Real.log (H.independenceNumber : ℝ) ≤ L * Real.log 2 :=
      (div_le_iff₀ h2).mp (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left h2le (by linarith : 0 ≤ L)
    nlinarith
  have hb : Real.log (2 + (H.independenceNumber : ℝ)) ≤ 3 * L := by
    calc
      _ ≤ Real.log (3 * (H.independenceNumber : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (H.independenceNumber : ℝ) :=
        Real.log_mul (by norm_num) (by linarith)
      _ ≤ 3 * L := by linarith
  change 1 + min (H.degeneracy : ℝ) _ ≤ 4 * min (H.degeneracy : ℝ) L
  rcases le_total (H.degeneracy : ℝ) L with h | h
  · rw [min_eq_left h]
    have := min_le_left (H.degeneracy : ℝ) (Real.log (2 + (H.independenceNumber : ℝ)))
    linarith
  · rw [min_eq_right h]
    have := min_le_right (H.degeneracy : ℝ) (Real.log (2 + (H.independenceNumber : ℝ)))
    linarith

theorem componentFactor_le_structuralFactor (H : Hypergraph) :
    H.componentFactor ≤ H.structuralFactor := by
  unfold componentFactor structuralFactor
  apply add_le_add_right
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨K, hK, rfl⟩)
  · exact le_min (Nat.cast_nonneg _) (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) H.independenceNumber; linarith))
  · apply min_le_min
    · exact_mod_cast (H.structure_hereditary K).1
    · apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.add_le_add_left (H.structure_hereditary K).2 2

/-- Derive Theorem 1.1 from balanced rounding, with one constant for both width
ranges. Nonemptiness matches the input convention in the manuscript. -/
theorem main_width_comparison_of_rounding (rounding : BalancedRounding) : MainWidthComparison := by
  obtain ⟨C, hC, hmain⟩ := regularized_main_width_comparison rounding
  refine ⟨48 * C, by positivity, ?_⟩
  intro H hne
  have ha := H.elementary_width_bounds.1
  have hl : 0 ≤ H.lambda := le_trans (by norm_num) (H.lambda_ge_one hne)
  have hfactor := H.componentFactor_le_structuralFactor.trans (H.structuralFactor_le_lambda hne)
  have hb : H.fhw ≤ (4 * C) * H.lambda * ((H.adw + 1) * Real.log (2 + H.adw)) := by
    have hh := (hmain H).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC.le)
        (by linarith : 0 ≤ H.adw + 1)) (Real.log_nonneg (by linarith)))
    calc
      H.fhw ≤ C * (4 * H.lambda) * (H.adw + 1) * Real.log (2 + H.adw) := hh
      _ = _ := by ring
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  constructor
  · intro hlarge
    have hlog : 0 ≤ Real.log H.adw := Real.log_nonneg (by linarith)
    have hscale : (H.adw + 1) * Real.log (2 + H.adw) ≤
        4 * H.adw * (Real.log H.adw / Real.log 2) := by
      have hupper : Real.log (2 + H.adw) ≤ 2 * Real.log H.adw := by
        calc
          _ ≤ Real.log (H.adw * H.adw) := Real.log_le_log (by linarith) (by nlinarith)
          _ = _ := by rw [Real.log_mul (by linarith) (by linarith)]; ring
      have hdiv : Real.log H.adw ≤ Real.log H.adw / Real.log 2 := by
        apply (le_div_iff₀ h2).mpr
        nlinarith
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hdiv)]
    have hh := hb.trans (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * C * H.lambda))
    have hp : 0 ≤ C * H.lambda * H.adw * (Real.log H.adw / Real.log 2) := by positivity
    nlinarith
  · intro hsmall
    have hscale : (H.adw + 1) * Real.log (2 + H.adw) ≤ 9 := by
      have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + H.adw)
      have hn : 0 ≤ Real.log (2 + H.adw) := Real.log_nonneg (by linarith)
      nlinarith
    have hh := hb.trans (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * C * H.lambda))
    nlinarith [mul_nonneg hC.le hl]

end Hypergraph
end Paper


