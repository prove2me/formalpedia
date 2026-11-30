-- Prove2me | Definitions.hex_8a.hex_e7.Def_SparseIncidenceHom_Lanzinger_Formalized1
-- name    : SparseIncidenceHom_Lanzinger_Formalized1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:14:15.080859+00:00
-- url     : https://prove2.me/theorems/8ae7cca4-d998-59ae-9762-fbd05d4134d1
-- title:
--   Lanzinger formalization: cover duality, separator basics (part 1)
-- statement:
--   First part of the deduction module of the external Lean formalization. It establishes elementary facts about fractional covers (attainment of the cover cost, LP duality $\rho^*_H(x)=\max\{\sum_v w_vx(v): w\in M_H\}$, restriction to induced subhypergraphs), connected components after deleting a separator, and the comparison of truncated distances for indicator demands.
--
--   **Formalization Note** Supporting library module (definitions together with proofs); split from `Paper/Formalized.lean` for size.
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file Paper/{Formalized}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_24.hex_18.Def_SparseIncidenceHom_Lanzinger_TrustBoundary

/-!
# Checked deductions from the mathematical specification

The specification is in `Paper/TrustBoundary.lean`. This module proves
`BalancedRounding → MainWidthComparison` without admitted proofs or custom
axioms. The existing internal proof uses the regularized separator bounds.
-/

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper
namespace Hypergraph

/-! ## Statement phase: elementary properties and the dependency chain -/

def oneBag (H : Hypergraph) : H.TreeDecomposition 0 where
  tree := ⊥
  isTree := by
    letI : Subsingleton (Fin (0 + 1)) := ⟨by intro a b; apply Fin.ext; omega⟩
    exact SimpleGraph.IsTree.of_subsingleton
  bag := fun _ => H.vertices
  bag_subset := fun _ => Subset.refl _
  edge_covered := fun e he => ⟨0, H.edge_subset e he⟩
  vertex_covered := fun v hv => ⟨0, hv⟩
  running_intersection := by
    letI : Subsingleton (Fin (0 + 1)) := ⟨by intro a b; apply Fin.ext; omega⟩
    exact fun _ _ => SimpleGraph.Preconnected.of_subsingleton

/-- Lower bounds pass to the optimum; the one-bag tree supplies an upper bound. -/
theorem optimalWidth_bounds (H : Hypergraph) (b : Finset ℕ → ℝ) {L : ℝ}
    (hb : ∀ S ⊆ H.vertices, L ≤ b S) :
    L ≤ H.optimalWidth b ∧ H.optimalWidth b ≤ b H.vertices := by
  have hlo : ∀ r ∈ {r | ∃ n, ∃ D : H.TreeDecomposition n, r = D.bagWidth b},
      L ≤ r := by
    rintro r ⟨n, D, rfl⟩
    exact (hb _ (D.bag_subset 0)).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)
  constructor
  · exact le_csInf ⟨_, 0, H.oneBag, rfl⟩ hlo
  · calc
      H.optimalWidth b ≤ H.oneBag.bagWidth b :=
        csInf_le ⟨L, hlo⟩ ⟨0, H.oneBag, rfl⟩
      _ = b H.vertices := by simp [TreeDecomposition.bagWidth, oneBag]

theorem optimalWidth_le_bagWidth (H : Hypergraph) (b : Finset ℕ → ℝ)
    (hb : ∀ S ⊆ H.vertices, 0 ≤ b S) {n : ℕ} (D : H.TreeDecomposition n) :
    H.optimalWidth b ≤ D.bagWidth b := by
  refine csInf_le ⟨0, ?_⟩ ⟨n, D, rfl⟩
  rintro r ⟨m, D', rfl⟩
  exact (hb _ (D'.bag_subset 0)).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)

/-- A finite demand has a cover because the hypergraph has no isolated vertices. -/
theorem cover_exists (H : Hypergraph) (x : ℕ → ℝ) : ∃ y, H.Cover x y := by
  let M : ℝ := ∑ v ∈ H.vertices, max 0 (x v)
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨fun _ => M, (fun _ _ => hM), ?_⟩
  intro v hv
  obtain ⟨e, he, hve⟩ := H.no_isolated v hv
  calc
    x v ≤ max 0 (x v) := le_max_right _ _
    _ ≤ M := single_le_sum (fun _ _ => le_max_left _ _) hv
    _ ≤ ∑ f ∈ H.edges.filter (fun f => v ∈ H.edge f), M :=
      single_le_sum (fun _ _ => hM) (mem_filter.mpr ⟨he, hve⟩)

theorem coverCost_nonneg (H : Hypergraph) (x : ℕ → ℝ) : 0 ≤ H.coverCost x := by
  unfold coverCost
  by_cases hs : {r : ℝ | ∃ y, H.Cover x y ∧ r = ∑ e ∈ H.edges, y e}.Nonempty
  · apply le_csInf hs
    rintro r ⟨y, hy, rfl⟩
    exact sum_nonneg hy.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sInf_empty]

theorem coverCost_le (H : Hypergraph) {x y : ℕ → ℝ} (hy : H.Cover x y) :
    H.coverCost x ≤ ∑ e ∈ H.edges, y e := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro r ⟨z, hz, rfl⟩
  exact sum_nonneg hz.1

theorem le_coverCost (H : Hypergraph) (x : ℕ → ℝ) {r : ℝ}
    (h : ∀ y, H.Cover x y → r ≤ ∑ e ∈ H.edges, y e) : r ≤ H.coverCost x := by
  obtain ⟨y, hy⟩ := H.cover_exists x
  refine le_csInf ⟨_, y, hy, rfl⟩ ?_
  rintro z ⟨y', hy', rfl⟩
  exact h y' hy'

theorem coverCost_mono (H : Hypergraph) {x z : ℕ → ℝ}
    (h : ∀ v ∈ H.vertices, x v ≤ z v) : H.coverCost x ≤ H.coverCost z := by
  apply H.le_coverCost
  intro y hy
  exact H.coverCost_le ⟨hy.1, fun v hv => (h v hv).trans (hy.2 v hv)⟩

/-- Capping a cover at one preserves feasibility for unit demands. -/
theorem cover_cap (H : Hypergraph) {x y : ℕ → ℝ} (hx : H.UnitDemand x)
    (hy : H.Cover x y) : H.Cover x (fun e => min (y e) 1) := by
  refine ⟨fun e he => le_min (hy.1 e he) (by norm_num), ?_⟩
  intro v hv
  by_cases h : ∃ e ∈ H.edges.filter (fun e => v ∈ H.edge e), 1 ≤ y e
  · obtain ⟨e, he, he1⟩ := h
    calc
      x v ≤ 1 := (hx v hv).2
      _ = min (y e) 1 := (min_eq_right he1).symm
      _ ≤ ∑ f ∈ H.edges.filter (fun f => v ∈ H.edge f), min (y f) 1 :=
        single_le_sum (fun f hf => le_min (hy.1 f (mem_filter.mp hf).1)
          (by norm_num)) he
  · convert hy.2 v hv using 1
    apply sum_congr rfl
    intro e he
    exact min_eq_left (le_of_not_ge (fun h1 => h ⟨e, he, h1⟩))

/-- The cover cost agrees with the cited paper's coefficients in [0,1]. -/
theorem coverCost_eq_capped (H : Hypergraph) {x : ℕ → ℝ} (hx : H.UnitDemand x) :
    H.coverCost x = sInf {r | ∃ y, H.Cover x y ∧
      (∀ e ∈ H.edges, y e ≤ 1) ∧ r = ∑ e ∈ H.edges, y e} := by
  obtain ⟨y, hy⟩ := H.cover_exists x
  have hne : {r | ∃ y, H.Cover x y ∧
      (∀ e ∈ H.edges, y e ≤ 1) ∧ r = ∑ e ∈ H.edges, y e}.Nonempty :=
    ⟨_, (fun e => min (y e) 1), H.cover_cap hx hy, fun _ _ => min_le_right _ _, rfl⟩
  have hb : BddBelow {r | ∃ y, H.Cover x y ∧
      (∀ e ∈ H.edges, y e ≤ 1) ∧ r = ∑ e ∈ H.edges, y e} := by
    refine ⟨0, ?_⟩
    rintro r ⟨z, hz, _, rfl⟩
    exact sum_nonneg hz.1
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro r ⟨z, hz, _, rfl⟩
    exact H.coverCost_le hz
  · apply H.le_coverCost
    intro z hz
    exact (csInf_le hb ⟨_, H.cover_cap hx hz, fun _ _ => min_le_right _ _, rfl⟩).trans
      (sum_le_sum (fun _ _ => min_le_left _ _))

/-- The minimum cover cost is attained, with coefficients in [0,1]. -/
theorem coverCost_attained (H : Hypergraph) {x : ℕ → ℝ} (hx : H.UnitDemand x) :
    ∃ y, H.Cover x y ∧ (∀ e ∈ H.edges, y e ≤ 1) ∧
      H.coverCost x = ∑ e ∈ H.edges, y e := by
  let E := {e // e ∈ H.edges}
  let extend : (E → ℝ) → ℕ → ℝ := fun z e => if he : e ∈ H.edges then z ⟨e, he⟩ else 0
  have hext (e : ℕ) : Continuous (fun z : E → ℝ => extend z e) := by
    dsimp [extend]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  let K : Set (E → ℝ) := Set.Icc 0 1 ∩ {z | H.Cover x (extend z)}
  have hclosed : IsClosed {z : E → ℝ | H.Cover x (extend z)} := by
    unfold Cover
    simp only [Set.setOf_and, Set.setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hext e)
    · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_finsetSum _ (fun e _ => hext e))
  have hcompact : IsCompact K := isCompact_Icc.inter_right hclosed
  have hmem (y : ℕ → ℝ) (hy : H.Cover x y) :
      (fun e : E => min (y e) 1) ∈ K := by
    have heq : ∀ e ∈ H.edges,
        extend (fun e : E => min (y e) 1) e = min (y e) 1 := by
      intro e he
      simp [extend, he]
    refine ⟨⟨fun e => le_min (hy.1 e e.property) (by norm_num),
      fun _ => min_le_right _ _⟩, ?_⟩
    refine ⟨fun e he => by rw [heq e he]; exact le_min (hy.1 e he) (by norm_num), ?_⟩
    intro v hv
    convert (H.cover_cap hx hy).2 v hv using 1
    apply sum_congr rfl
    intro e he
    exact heq e (mem_filter.mp he).1
  obtain ⟨y0, hy0⟩ := H.cover_exists x
  have hcont : Continuous (fun z : E → ℝ => ∑ e ∈ H.edges, extend z e) :=
    continuous_finsetSum _ (fun e _ => hext e)
  obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨_, hmem y0 hy0⟩ hcont.continuousOn
  refine ⟨extend z, hz.2, ?_, le_antisymm (H.coverCost_le hz.2) ?_⟩
  · intro e he
    simpa [extend, he] using hz.1.2 ⟨e, he⟩
  · apply H.le_coverCost
    intro y hy
    calc
      (∑ e ∈ H.edges, extend z e) ≤
          ∑ e ∈ H.edges, extend (fun e : E => min (y e) 1) e := hmin (hmem y hy)
      _ ≤ ∑ e ∈ H.edges, y e := by
        apply sum_le_sum
        intro e he
        simpa [extend, he] using min_le_left (y e) 1

theorem modularWeight_vertex_le_one (H : Hypergraph) {w : ℕ → ℝ}
    (hw : H.ModularWeight w) {v : ℕ} (hv : v ∈ H.vertices) : w v ≤ 1 := by
  obtain ⟨e, he, hve⟩ := H.no_isolated v hv
  exact (single_le_sum (fun u _ => hw.1 u) hve).trans (hw.2 e he)

theorem modularValue_submodular (H : Hypergraph) {w : ℕ → ℝ}
    (hw : H.ModularWeight w) : H.SubmodularWeight (modularValue w) := by
  refine ⟨by simp [modularValue], ?_, ?_, hw.2⟩
  · intro A hA B hB hAB
    exact sum_le_sum_of_subset_of_nonneg hAB (fun v _ _ => hw.1 v)
  · intro A hA B hB
    exact sum_union_inter.le

theorem incident_edges_induce (H : Hypergraph) {W : Finset ℕ} {v : ℕ} (hv : v ∈ W) :
    (H.induce W).edges.filter (fun e => v ∈ (H.induce W).edge e) =
      H.edges.filter (fun e => v ∈ H.edge e) := by
  ext e
  simp only [induce, mem_filter, mem_inter]
  constructor
  · rintro ⟨⟨he, _⟩, hve, _⟩; exact ⟨he, hve⟩
  · rintro ⟨he, hve⟩
    exact ⟨⟨he, ⟨v, mem_inter.mpr ⟨hve, hv⟩⟩⟩, hve, hv⟩

theorem cover_restriction (H : Hypergraph) {X W : Finset ℕ}
    (hXW : X ⊆ W) :
    (H.induce W).setCoverCost X = H.setCoverCost X := by
  change (H.induce W).coverCost (indicator X) = H.coverCost (indicator X)
  apply le_antisymm
  · apply H.le_coverCost
    intro y hy
    have hy' : (H.induce W).Cover (indicator X) y := by
      refine ⟨fun e he => hy.1 e (mem_filter.mp he).1, ?_⟩
      intro v hv
      rw [H.incident_edges_induce (mem_inter.mp hv).2]
      exact hy.2 v (mem_inter.mp hv).1
    exact ((H.induce W).coverCost_le hy').trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ => hy.1 e he))
  · apply (H.induce W).le_coverCost
    intro y hy
    let y' : ℕ → ℝ := fun e => if e ∈ (H.induce W).edges then y e else 0
    have hy'nonneg : ∀ e, 0 ≤ y' e := by
      intro e
      dsimp [y']
      split_ifs with he
      · exact hy.1 e he
      · exact le_rfl
    have hy' : H.Cover (indicator X) y' := by
      refine ⟨fun e _ => hy'nonneg e, ?_⟩
      intro v hv
      by_cases hvW : v ∈ W
      · have hcov := hy.2 v (mem_inter.mpr ⟨hv, hvW⟩)
        rw [← H.incident_edges_induce hvW]
        convert hcov using 1
        apply sum_congr rfl
        intro e he
        simp only [y', if_pos (mem_filter.mp he).1]
      · have hvX : v ∉ X := fun h => hvW (hXW h)
        simp only [indicator, if_neg hvX]
        exact sum_nonneg (fun e _ => hy'nonneg e)
    calc
      H.coverCost (indicator X) ≤ ∑ e ∈ H.edges, y' e := H.coverCost_le hy'
      _ = ∑ e ∈ (H.induce W).edges, y e := by
        dsimp [y']
        rw [← sum_filter]
        congr 1
        ext e
        simp only [induce, mem_filter, and_self_left]

/-- Nonpositive demands have zero cover cost. -/
theorem coverCost_eq_zero_of_nonpos (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, x v ≤ 0) : H.coverCost x = 0 := by
  apply le_antisymm _ (H.coverCost_nonneg x)
  have hy : H.Cover x (fun _ => 0) := ⟨by simp, by simpa using hx⟩
  simpa using H.coverCost_le hy

theorem cover_add (H : Hypergraph) {x z y u : ℕ → ℝ}
    (hy : H.Cover x y) (hu : H.Cover z u) : H.Cover (x + z) (y + u) := by
  refine ⟨fun e he => add_nonneg (hy.1 e he) (hu.1 e he), ?_⟩
  intro v hv
  simpa [Pi.add_apply, sum_add_distrib] using add_le_add (hy.2 v hv) (hu.2 v hv)

theorem coverCost_add_le (H : Hypergraph) (x z : ℕ → ℝ) :
    H.coverCost (x + z) ≤ H.coverCost x + H.coverCost z := by
  have h : H.coverCost (x + z) - H.coverCost z ≤ H.coverCost x := by
    apply H.le_coverCost
    intro y hy
    have h' : H.coverCost (x + z) - ∑ e ∈ H.edges, y e ≤ H.coverCost z := by
      apply H.le_coverCost
      intro u hu
      have := H.coverCost_le (H.cover_add hy hu)
      simp only [Pi.add_apply, sum_add_distrib] at this
      linarith
    linarith
  linarith

theorem cover_smul (H : Hypergraph) {x y : ℕ → ℝ} (hy : H.Cover x y)
    {c : ℝ} (hc : 0 ≤ c) : H.Cover (c • x) (c • y) := by
  refine ⟨fun e he => mul_nonneg hc (hy.1 e he), ?_⟩
  intro v hv
  simpa [Pi.smul_apply, smul_eq_mul, mul_sum] using
    mul_le_mul_of_nonneg_left (hy.2 v hv) hc

theorem coverCost_smul_le (H : Hypergraph) (x : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    H.coverCost (c • x) ≤ c * H.coverCost x := by
  rw [mul_comm c, ← div_le_iff₀ hc]
  apply H.le_coverCost
  intro y hy
  rw [div_le_iff₀ hc]
  simpa [Pi.smul_apply, smul_eq_mul, mul_sum, mul_comm] using
    H.coverCost_le (H.cover_smul hy hc.le)

theorem coverCost_smul (H : Hypergraph) (x : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    H.coverCost (c • x) = c * H.coverCost x := by
  apply le_antisymm (H.coverCost_smul_le x hc)
  have hi := H.coverCost_smul_le (c • x) (inv_pos.mpr hc)
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hi
  have := mul_le_mul_of_nonneg_left hi hc.le
  simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using this

/-- Supporting functional for the sublinear cover cost (finite LP duality). -/
theorem coverCost_support (H : Hypergraph) (x : ℕ → ℝ) :
    ∃ g : (ℕ → ℝ) →ₗ[ℝ] ℝ, g x = H.coverCost x ∧ ∀ z, g z ≤ H.coverCost z := by
  by_cases hx : x = 0
  · subst x
    refine ⟨0, ?_, fun z => H.coverCost_nonneg z⟩
    simp [H.coverCost_eq_zero_of_nonpos (x := 0) (by simp)]
  let f : (ℕ → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (H.coverCost x) hx
  have hf : ∀ z : f.domain, f z ≤ H.coverCost z := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp only [f, LinearPMap.mkSpanSingleton, LinearPMap.mkSpanSingleton'_apply,
      RingHom.id_apply, smul_eq_mul]
    by_cases hc : 0 < c
    · exact (H.coverCost_smul x hc).ge
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc)
        (H.coverCost_nonneg x)).trans (H.coverCost_nonneg _)
  obtain ⟨g, hg, hbound⟩ := exists_extension_of_le_sublinear f H.coverCost
    (fun c hc z => H.coverCost_smul z hc) H.coverCost_add_le hf
  refine ⟨g, ?_, hbound⟩
  exact (hg ⟨x, Submodule.mem_span_singleton_self x⟩).trans
    (LinearPMap.mkSpanSingleton_apply ℝ ℝ hx _)

/-- The greedy supporting modular function for a finite polymatroid.
The induction contracts one vertex; the resulting weights are supported on U. -/
theorem submodular_support (U : Finset ℕ) (b : Finset ℕ → ℝ)
    (h0 : b ∅ = 0)
    (hm : ∀ A ⊆ U, ∀ B ⊆ U, A ⊆ B → b A ≤ b B)
    (hs : ∀ A ⊆ U, ∀ B ⊆ U, b (A ∪ B) + b (A ∩ B) ≤ b A + b B) :
    ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∉ U, w v = 0) ∧
      modularValue w U = b U ∧ ∀ A ⊆ U, modularValue w A ≤ b A := by
  induction U using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨fun _ => 0, by simp, by simp, by simpa [modularValue] using h0.symm, ?_⟩
    intro A hA
    have : A = ∅ := subset_empty.mp hA
    simp [this, modularValue, h0]
  | @insert v U hv ih =>
    let g : Finset ℕ → ℝ := fun A => b (insert v A) - b {v}
    have hg0 : g ∅ = 0 := by simp [g]
    have hgm : ∀ A ⊆ U, ∀ B ⊆ U, A ⊆ B → g A ≤ g B := by
      intro A hA B hB hAB
      exact sub_le_sub_right (hm _ (insert_subset_insert v hA) _
        (insert_subset_insert v hB) (insert_subset_insert v hAB)) _
    have hgs : ∀ A ⊆ U, ∀ B ⊆ U,
        g (A ∪ B) + g (A ∩ B) ≤ g A + g B := by
      intro A hA B hB
      have h := hs (insert v A) (insert_subset_insert v hA)
        (insert v B) (insert_subset_insert v hB)
      have hi : insert v A ∩ insert v B = insert v (A ∩ B) := by
        ext u; simp only [mem_inter, mem_insert]; tauto
      simp only [insert_union, union_insert, insert_idem, hi] at h
      dsimp [g]
      linarith
    obtain ⟨w, hw, hwout, hwsum, hwle⟩ := ih g hg0 hgm hgs
    let z : ℕ → ℝ := fun u => if u = v then b {v} else w u
    have hbv : 0 ≤ b {v} := by
      have h := hm ∅ (empty_subset _) {v} (by simp) (empty_subset _)
      simpa [h0] using h
    have hzsum : ∀ A ⊆ U, modularValue z A = modularValue w A := by
      intro A hA
      apply sum_congr rfl
      intro u hu
      have huv : u ≠ v := by intro heq; subst u; exact hv (hA hu)
      simp only [z, if_neg huv]
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro u; dsimp [z]; split_ifs <;> first | exact hbv | exact hw u
    · intro u hu
      have huv : u ≠ v := by intro h; subst u; exact hu (mem_insert_self _ _)
      have huU : u ∉ U := fun h => hu (mem_insert_of_mem h)
      simp [z, huv, hwout u huU]
    · change (∑ u ∈ insert v U, z u) = _
      rw [sum_insert hv]
      change z v + modularValue z U = _
      rw [hzsum U (Subset.refl U), hwsum]
      simp [z, g]
    · intro A hA
      by_cases hvA : v ∈ A
      · have hAU : A.erase v ⊆ U := by
          intro u hu
          have huA := (mem_erase.mp hu).2
          rcases mem_insert.mp (hA huA) with h | h
          · exact False.elim ((mem_erase.mp hu).1 h)
          · exact h
        have hle := hwle (A.erase v) hAU
        dsimp [g] at hle
        rw [insert_erase hvA] at hle
        calc
          modularValue z A = z v + modularValue z (A.erase v) := by
            simpa [modularValue, add_comm] using (sum_erase_add A z hvA).symm
          _ = b {v} + modularValue w (A.erase v) := by
            rw [hzsum _ hAU]; simp [z]
          _ ≤ b A := by linarith
      · have hAU : A ⊆ U := by
          intro u hu
          rcases mem_insert.mp (hA hu) with h | h
          · subst u; exact False.elim (hvA hu)
          · exact h
        rw [hzsum A hAU]
        have hle := hwle A hAU
        have hsub := hs {v} (by simp) A hA
        have hinter : ({v} : Finset ℕ) ∩ A = ∅ := by simp [hvA]
        simp only [singleton_union, hinter, h0, add_zero] at hsub
        dsimp [g] at hle
        linarith

theorem sum_incidence_swap (H : Hypergraph) (f : ℕ → ℕ → ℝ) :
    (∑ v ∈ H.vertices, ∑ e ∈ H.edges.filter (fun e => v ∈ H.edge e), f v e) =
      ∑ e ∈ H.edges, ∑ v ∈ H.edge e, f v e := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter]
  congr 1
  ext v
  simp only [mem_filter]
  exact ⟨And.right, fun hv => ⟨H.edge_subset e he hv, hv⟩⟩

theorem modular_le_coverCost (H : Hypergraph) {w : ℕ → ℝ} (hw : H.ModularWeight w)
    (x : ℕ → ℝ) : (∑ v ∈ H.vertices, w v * x v) ≤ H.coverCost x := by
  apply H.le_coverCost
  intro y hy
  calc
    (∑ v ∈ H.vertices, w v * x v) ≤
        ∑ v ∈ H.vertices, w v * (∑ e ∈ H.edges.filter (fun e => v ∈ H.edge e), y e) :=
      sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hy.2 v hv) (hw.1 v))
    _ = ∑ v ∈ H.vertices, ∑ e ∈ H.edges.filter (fun e => v ∈ H.edge e), w v * y e := by
      simp_rw [mul_sum]
    _ = ∑ e ∈ H.edges, ∑ v ∈ H.edge e, w v * y e := H.sum_incidence_swap _
    _ ≤ ∑ e ∈ H.edges, y e := by
      apply sum_le_sum
      intro e he
      rw [← sum_mul]
      exact mul_le_of_le_one_left (hy.1 e he) (hw.2 e he)

theorem cover_duality (H : Hypergraph) {x : ℕ → ℝ} (_hx : H.UnitDemand x) :
    ∃ w, H.ModularWeight w ∧ H.coverCost x = ∑ v ∈ H.vertices, w v * x v ∧
      ∀ w', H.ModularWeight w' → (∑ v ∈ H.vertices, w' v * x v) ≤ H.coverCost x := by
  obtain ⟨g, hgx, hg⟩ := H.coverCost_support x
  let w : ℕ → ℝ := fun v => g (Pi.single v 1)
  have hw0 : ∀ v, 0 ≤ w v := by
    intro v
    have hz : H.coverCost (-Pi.single v 1) = 0 := by
      apply H.coverCost_eq_zero_of_nonpos
      intro u hu
      simp only [Pi.neg_apply, Pi.single_apply]
      split_ifs <;> norm_num
    have hh := hg (-Pi.single v 1)
    rw [hz, map_neg] at hh
    dsimp [w]
    linarith
  have hsum (S : Finset ℕ) (z : ℕ → ℝ) :
      g (∑ v ∈ S, z v • Pi.single v (1 : ℝ)) = ∑ v ∈ S, z v * w v := by
    simp [map_sum, map_smul, smul_eq_mul, w]
  have hsingle (S : Finset ℕ) (z : ℕ → ℝ) (u : ℕ) :
      (∑ v ∈ S, z v • Pi.single v (1 : ℝ)) u = if u ∈ S then z u else 0 := by
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hwE : ∀ e ∈ H.edges, ∑ v ∈ H.edge e, w v ≤ 1 := by
    intro e he
    have heq : (∑ v ∈ H.edge e, (1 : ℝ) • Pi.single v (1 : ℝ)) = indicator (H.edge e) := by
      ext u
      exact hsingle (H.edge e) (fun _ => 1) u
    have hcover : H.Cover (indicator (H.edge e)) (Pi.single e 1) := by
      refine ⟨?_, ?_⟩
      · intro f hf
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      · intro v hv
        by_cases hve : v ∈ H.edge e
        · simp [indicator, hve, Pi.single_apply, he]
        · simp only [indicator, if_neg hve]
          apply sum_nonneg
          intro f hf
          simp only [Pi.single_apply]
          split_ifs <;> norm_num
    have hc : H.setCoverCost (H.edge e) ≤ 1 := by
      simpa [setCoverCost, Pi.single_apply, he] using H.coverCost_le hcover
    have hh := (hg (indicator (H.edge e))).trans hc
    rw [← heq, hsum] at hh
    simpa using hh
  have hrepr : g x = ∑ v ∈ H.vertices, x v * w v := by
    let z := ∑ v ∈ H.vertices, x v • Pi.single v (1 : ℝ)
    have hz : ∀ v ∈ H.vertices, (x - z) v = 0 := by
      intro v hv
      simp [Pi.sub_apply, z, hsingle, hv]
    have hpos := hg (x - z)
    have hneg := hg (-(x - z))
    rw [H.coverCost_eq_zero_of_nonpos (fun v hv => le_of_eq (hz v hv))] at hpos
    rw [H.coverCost_eq_zero_of_nonpos (by intro v hv; simp [hz v hv]), map_neg] at hneg
    have heq : g (x - z) = 0 := by linarith
    rw [map_sub] at heq
    exact (sub_eq_zero.mp heq).trans (hsum _ _)
  refine ⟨w, ⟨hw0, hwE⟩, ?_, fun w' hw' => H.modular_le_coverCost hw' x⟩
  rw [← hgx, hrepr]
  apply sum_congr rfl
  intro v hv
  exact mul_comm _ _

theorem submodular_le_setCoverCost (H : Hypergraph) {b : Finset ℕ → ℝ}
    (hb : H.SubmodularWeight b) {S : Finset ℕ} (hS : S ⊆ H.vertices) :
    b S ≤ H.setCoverCost S := by
  obtain ⟨w, hw, hout, hsum, hdom⟩ := submodular_support S b hb.1
    (fun A hA B hB hAB => hb.2.1 A (hA.trans hS) B (hB.trans hS) hAB)
    (fun A hA B hB => hb.2.2.1 A (hA.trans hS) B (hB.trans hS))
  have hweight : H.ModularWeight w := by
    refine ⟨hw, ?_⟩
    intro e he
    have hrestrict : modularValue w (H.edge e) = modularValue w (H.edge e ∩ S) := by
      symm
      apply sum_subset inter_subset_left
      intro v hv hnot
      exact hout v (fun hvS => hnot (mem_inter.mpr ⟨hv, hvS⟩))
    change modularValue w (H.edge e) ≤ 1
    rw [hrestrict]
    exact (hdom _ inter_subset_right).trans
      ((hb.2.1 _ (inter_subset_left.trans (H.edge_subset e he)) _
        (H.edge_subset e he) inter_subset_left).trans (hb.2.2.2 e he))
  calc
    b S = modularValue w S := hsum.symm
    _ = ∑ v ∈ H.vertices, w v * indicator S v := by
      simp only [modularValue, indicator, mul_ite, mul_one, mul_zero, ← sum_filter]
      congr 1
      ext v
      simp only [mem_filter]
      exact ⟨fun hv => ⟨hS hv, hv⟩, And.right⟩
    _ ≤ H.setCoverCost S := H.modular_le_coverCost hweight _

theorem optimal_submodular_le_fhw (H : Hypergraph) {b : Finset ℕ → ℝ}
    (hb : H.SubmodularWeight b) : H.optimalWidth b ≤ H.fhw := by
  refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
  rintro r ⟨n, D, rfl⟩
  have hn : ∀ S ⊆ H.vertices, 0 ≤ b S := by
    intro S hS
    have h := hb.2.1 ∅ (empty_subset _) S hS (empty_subset _)
    simpa [hb.1] using h
  apply (H.optimalWidth_le_bagWidth b hn D).trans
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro r ⟨t, rfl⟩
  exact (H.submodular_le_setCoverCost hb (D.bag_subset t)).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩)

theorem width_hierarchy (H : Hypergraph) : H.adw ≤ H.subw ∧ H.subw ≤ H.fhw := by
  have hz : H.ModularWeight (fun _ => 0) := ⟨by simp, by simp⟩
  have hbound : ∀ r ∈ {r | ∃ b, H.SubmodularWeight b ∧ r = H.optimalWidth b},
      r ≤ H.fhw := by
    rintro r ⟨b, hb, rfl⟩
    exact H.optimal_submodular_le_fhw hb
  constructor
  · refine csSup_le ⟨_, _, hz, rfl⟩ ?_
    rintro r ⟨w, hw, rfl⟩
    exact le_csSup ⟨H.fhw, hbound⟩ ⟨modularValue w, H.modularValue_submodular hw, rfl⟩
  · exact csSup_le ⟨_, _, H.modularValue_submodular hz, rfl⟩ hbound

theorem elementary_width_bounds (H : Hypergraph) :
    0 ≤ H.adw ∧ H.adw ≤ H.vertices.card ∧ 0 ≤ H.fhw := by
  have hbound : ∀ r ∈ {r | ∃ w, H.ModularWeight w ∧
      r = H.optimalWidth (modularValue w)}, r ≤ (H.vertices.card : ℝ) := by
    rintro r ⟨w, hw, rfl⟩
    calc
      H.optimalWidth (modularValue w) ≤ modularValue w H.vertices :=
        (H.optimalWidth_bounds _ (fun S _ => sum_nonneg (fun v _ => hw.1 v))).2
      _ ≤ (H.vertices.card : ℝ) := by
        simpa [modularValue] using
          (sum_le_sum (fun v hv => H.modularWeight_vertex_le_one hw hv))
  have hzero : H.ModularWeight (fun _ => 0) := ⟨by simp, by simp⟩
  refine ⟨?_, csSup_le ⟨_, _, hzero, rfl⟩ hbound, ?_⟩
  · exact (H.optimalWidth_bounds (modularValue (fun _ => 0))
      (fun S _ => by simp [modularValue])).1.trans
        (le_csSup ⟨_, hbound⟩ ⟨_, hzero, rfl⟩)
  · exact (H.optimalWidth_bounds _ (fun S _ => H.coverCost_nonneg (indicator S))).1

theorem adw_ge_one (H : Hypergraph) (hH : H.vertices.Nonempty) : 1 ≤ H.adw := by
  obtain ⟨v, hv⟩ := hH
  let w : ℕ → ℝ := fun u => if u = v then 1 else 0
  have hw : H.ModularWeight w := by
    constructor
    · intro u; dsimp [w]; split_ifs <;> norm_num
    · intro e he; simp [w]; split_ifs <;> norm_num
  have hlower : 1 ≤ H.optimalWidth (modularValue w) := by
    unfold optimalWidth
    refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
    rintro r ⟨n, D, rfl⟩
    obtain ⟨t, ht⟩ := D.vertex_covered v hv
    have hmem : modularValue w (D.bag t) ∈
        Set.range (fun t => modularValue w (D.bag t)) := ⟨t, rfl⟩
    have hle := le_csSup (Set.finite_range _).bddAbove hmem
    simpa [TreeDecomposition.bagWidth, modularValue, w, ht] using hle
  apply hlower.trans
  unfold adw
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  refine ⟨H.vertices.card, ?_⟩
  rintro r ⟨w', hw', rfl⟩
  calc
    H.optimalWidth (modularValue w') ≤ modularValue w' H.vertices :=
      (H.optimalWidth_bounds _ (fun S _ => sum_nonneg (fun u _ => hw'.1 u))).2
    _ ≤ (H.vertices.card : ℝ) := by
      simpa [modularValue] using
        (sum_le_sum (fun u hu => H.modularWeight_vertex_le_one hw' hu))

theorem componentFactor_ge_one (H : Hypergraph) : 1 ≤ H.componentFactor := by
  have hfin : {r : ℝ | ∃ C ∈ H.components,
      r = min ((H.induce C).degeneracy : ℝ)
        (Real.log (2 + ((H.induce C).independenceNumber : ℝ)))}.Finite := by
    apply Set.Finite.subset (H.components.finite_toSet.image
      (fun C => min ((H.induce C).degeneracy : ℝ)
        (Real.log (2 + ((H.induce C).independenceNumber : ℝ)))))
    rintro r ⟨C, hC, rfl⟩
    exact ⟨C, hC, rfl⟩
  have hzero := le_csSup (hfin.insert 0).bddAbove (Set.mem_insert 0 _)
  unfold componentFactor
  linarith

theorem structure_hereditary (H : Hypergraph) (W : Finset ℕ) :
    (H.induce W).degeneracy ≤ H.degeneracy ∧
    (H.induce W).independenceNumber ≤ H.independenceNumber := by
  constructor
  · have hnodes : (H.induce W).incidenceVertices ⊆ H.incidenceVertices := by
      intro z hz
      cases z <;> simp_all [incidenceVertices, induce]
    have hadj : ∀ a b, (H.induce W).incidence.Adj a b → H.incidence.Adj a b := by
      intro a b
      cases a <;> cases b <;> simp [incidence, induce] <;> tauto
    have hdeg : ∀ S ⊆ H.incidenceVertices, S.Nonempty →
        ∃ v ∈ S, (S.filter (H.incidence.Adj v)).card ≤ H.degeneracy := by
      refine csInf_mem (s := {d : ℕ | ∀ S ⊆ H.incidenceVertices, S.Nonempty →
        ∃ v ∈ S, (S.filter (H.incidence.Adj v)).card ≤ d}) ?_
      refine ⟨H.incidenceVertices.card, ?_⟩
      intro S hS hne
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, (card_filter_le _ _).trans (card_le_card hS)⟩
    refine csInf_le (OrderBot.bddBelow _) ?_
    intro S hS hne
    obtain ⟨v, hv, hd⟩ := hdeg S (hS.trans hnodes) hne
    refine ⟨v, hv, le_trans ?_ hd⟩
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, hadj v z (mem_filter.mp hz).2⟩
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hSV, hind⟩ := mem_filter.mp hS
    have hsub : S ⊆ H.vertices ∩ W := mem_powerset.mp hSV
    refine Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr
      (fun v hv => (mem_inter.mp (hsub hv)).1), ?_⟩)
    intro u hu v hv huv
    obtain ⟨hne, e, he, hue, hve⟩ := huv
    have huW := (mem_inter.mp (hsub hu)).2
    have hvW := (mem_inter.mp (hsub hv)).2
    apply hind u hu v hv
    exact ⟨hne, e, mem_filter.mpr ⟨he, ⟨u, mem_inter.mpr ⟨hue, huW⟩⟩⟩,
      mem_inter.mpr ⟨hue, huW⟩, mem_inter.mpr ⟨hve, hvW⟩⟩

theorem primal_induce_adj (H : Hypergraph) (W : Finset ℕ) {u v : ℕ}
    (hu : u ∈ W) (hv : v ∈ W) :
    (H.induce W).primal.Adj u v ↔ H.primal.Adj u v := by
  constructor
  · rintro ⟨huv, e, he, hue, hve⟩
    exact ⟨huv, e, (mem_filter.mp he).1, (mem_inter.mp hue).1, (mem_inter.mp hve).1⟩
  · rintro ⟨huv, e, he, hue, hve⟩
    exact ⟨huv, e, mem_filter.mpr ⟨he, ⟨u, mem_inter.mpr ⟨hue, hu⟩⟩⟩,
      mem_inter.mpr ⟨hue, hu⟩, mem_inter.mpr ⟨hve, hv⟩⟩

def TreeDecomposition.restrict {H : Hypergraph} {n : ℕ}
    (D : H.TreeDecomposition n) (W : Finset ℕ) : (H.induce W).TreeDecomposition n where
  tree := D.tree
  isTree := D.isTree
  bag := fun t => D.bag t ∩ W
  bag_subset := by
    intro t v hv
    exact mem_inter.mpr ⟨D.bag_subset t (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
  edge_covered := by
    intro e he
    obtain ⟨t, ht⟩ := D.edge_covered e (mem_filter.mp he).1
    exact ⟨t, fun v hv => mem_inter.mpr ⟨ht (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩⟩
  vertex_covered := by
    intro v hv
    obtain ⟨t, ht⟩ := D.vertex_covered v (mem_inter.mp hv).1
    exact ⟨t, mem_inter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
  running_intersection := by
    intro v hv
    have hvW := (mem_inter.mp hv).2
    have hs : {t : Fin (n + 1) | v ∈ D.bag t ∩ W} = {t | v ∈ D.bag t} := by
      ext t
      simp only [Set.mem_setOf_eq, mem_inter, hvW, and_true]
    rw [hs]
    exact D.running_intersection v (mem_inter.mp hv).1

theorem optimal_modular_le_adw (H : Hypergraph) {w : ℕ → ℝ} (hw : H.ModularWeight w) :
    H.optimalWidth (modularValue w) ≤ H.adw := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  refine ⟨H.vertices.card, ?_⟩
  rintro r ⟨w', hw', rfl⟩
  calc
    H.optimalWidth (modularValue w') ≤ modularValue w' H.vertices :=
      (H.optimalWidth_bounds _ (fun S _ => sum_nonneg (fun u _ => hw'.1 u))).2
    _ ≤ (H.vertices.card : ℝ) := by
      simpa [modularValue] using
        (sum_le_sum (fun u hu => H.modularWeight_vertex_le_one hw' hu))

theorem width_hereditary (H : Hypergraph) (W : Finset ℕ) :
    (H.induce W).adw ≤ H.adw ∧ (H.induce W).fhw ≤ H.fhw := by
  constructor
  · have hz : (H.induce W).ModularWeight (fun _ => 0) := ⟨by simp, by simp⟩
    refine csSup_le ⟨_, _, hz, rfl⟩ ?_
    rintro r ⟨w, hw, rfl⟩
    let w' : ℕ → ℝ := fun v => if v ∈ W then w v else 0
    have hsum : ∀ S : Finset ℕ, (∑ v ∈ S, w' v) = ∑ v ∈ S ∩ W, w v := by
      intro S
      simp only [w', ← sum_filter]
      congr 1
    have hw' : H.ModularWeight w' := by
      constructor
      · intro v; dsimp [w']; split_ifs <;> first | exact hw.1 v | exact le_rfl
      · intro e he
        rw [hsum]
        by_cases hn : (H.edge e ∩ W).Nonempty
        · exact hw.2 e (mem_filter.mpr ⟨he, hn⟩)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty]
          norm_num
    apply le_trans ?_ (H.optimal_modular_le_adw hw')
    refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
    rintro r ⟨n, D, rfl⟩
    calc
      (H.induce W).optimalWidth (modularValue w) ≤ (D.restrict W).bagWidth (modularValue w) :=
        (H.induce W).optimalWidth_le_bagWidth _
          (fun S _ => sum_nonneg (fun v _ => hw.1 v)) _
      _ = D.bagWidth (modularValue w') := by
        unfold TreeDecomposition.bagWidth
        apply congrArg sSup
        exact congrArg Set.range (funext fun t => (hsum (D.bag t)).symm)
  · refine le_csInf ⟨_, 0, H.oneBag, rfl⟩ ?_
    rintro r ⟨n, D, rfl⟩
    apply le_trans ((H.induce W).optimalWidth_le_bagWidth _
      (fun S _ => (H.induce W).coverCost_nonneg (indicator S)) (D.restrict W))
    refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro r ⟨t, rfl⟩
    have hcost : (H.induce W).setCoverCost (D.bag t ∩ W) ≤ H.setCoverCost (D.bag t) := by
      rw [H.cover_restriction inter_subset_right]
      apply H.coverCost_mono
      intro v hv
      dsimp [indicator]
      split_ifs <;> simp_all
    exact hcost.trans (le_csSup (Set.finite_range _).bddAbove ⟨t, rfl⟩)

theorem component_connected (H : Hypergraph) {C : Finset ℕ} (hC : C ∈ H.components) :
    (H.induce C).Connected := by
  obtain ⟨hCV, a, ha, hreach⟩ := mem_filter.mp hC
  have hsub : C ⊆ H.vertices := mem_powerset.mp hCV
  have lift_walk : ∀ {u v : ℕ}, H.primal.Walk u v → u ∈ C →
      (H.induce C).primal.Reachable u v := by
    intro u v p
    induction p with
    | nil => intro _; exact .rfl
    | @cons u v z huv p ih =>
      intro hu
      obtain ⟨hne, e, he, hue, hve⟩ := huv
      have hvV := H.edge_subset e he hve
      have huv' : H.primal.Adj u v := ⟨hne, e, he, hue, hve⟩
      have hvC : v ∈ C := (hreach v hvV).mpr
        (((hreach u (hsub hu)).mp hu).trans huv'.reachable)
      exact ((H.primal_induce_adj C hu hvC).mpr huv').reachable.trans (ih hvC)
  refine ⟨⟨a, mem_inter.mpr ⟨hsub ha, ha⟩⟩, ?_⟩
  intro u hu v hv
  have huC := (mem_inter.mp hu).2
  have hvC := (mem_inter.mp hv).2
  obtain ⟨p⟩ := ((hreach u (hsub huC)).mp huC).symm.trans
    ((hreach v (hsub hvC)).mp hvC)
  exact lift_walk p huC

theorem component_factor_le_componentFactor (H : Hypergraph) {C : Finset ℕ}
    (hC : C ∈ H.components) : (H.induce C).structuralFactor ≤ H.componentFactor := by
  have hfin : {r : ℝ | ∃ C ∈ H.components,
      r = min ((H.induce C).degeneracy : ℝ)
        (Real.log (2 + ((H.induce C).independenceNumber : ℝ)))}.Finite := by
    apply Set.Finite.subset (H.components.finite_toSet.image
      (fun C => min ((H.induce C).degeneracy : ℝ)
        (Real.log (2 + ((H.induce C).independenceNumber : ℝ)))))
    rintro r ⟨C, hC, rfl⟩
    exact ⟨C, hC, rfl⟩
  have hle := le_csSup (hfin.insert 0).bddAbove (Set.mem_insert_of_mem 0 ⟨C, hC, rfl⟩)
  unfold structuralFactor componentFactor
  linarith

/-- A walk starting in the hypergraph never visits the unused ambient vertices. -/
theorem walk_vertices (H : Hypergraph) {u v : ℕ} (p : H.primal.Walk u v)
    (hu : u ∈ H.vertices) : ∀ z ∈ p.support, z ∈ H.vertices := by
  induction p with
  | nil => simpa using hu
  | @cons u v t huv p ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · obtain ⟨_, e, he, _, hve⟩ := huv
      exact ih (H.edge_subset e he hve) z hz

theorem walk_reachable_induce (H : Hypergraph) {u v : ℕ} (p : H.primal.Walk u v)
    {W : Finset ℕ} (hW : ∀ z ∈ p.support, z ∈ W) :
    (H.induce W).primal.Reachable u v := by
  induction p with
  | nil => exact .rfl
  | @cons u v t huv p ih =>
    have huW := hW u (List.mem_cons_self)
    have hvW := hW v (List.mem_cons_of_mem _ p.start_mem_support)
    exact ((H.primal_induce_adj W huW hvW).mpr huv).reachable.trans
      (ih (fun z hz => hW z (List.mem_cons_of_mem _ hz)))

theorem primal_induce_le (H : Hypergraph) (W : Finset ℕ) :
    (H.induce W).primal ≤ H.primal := by
  rintro u v ⟨hne, e, he, hue, hve⟩
  exact ⟨hne, e, (mem_filter.mp he).1, (mem_inter.mp hue).1, (mem_inter.mp hve).1⟩

theorem vertexDistance_indicator (H : Hypergraph) (S : Finset ℕ) {u v : ℕ}
    (hu : u ∈ H.vertices) (_hv : v ∈ H.vertices) :
    H.vertexDistance (indicator S) u v =
      if u ∉ S ∧ v ∉ S ∧ (H.induce (H.vertices \ S)).primal.Reachable u v
      then 0 else 1 := by
  have hnonneg : ∀ z, 0 ≤ indicator S z := by intro z; simp [indicator]; split_ifs <;> norm_num
  let costs : Set ℝ := insert 1 {r | ∃ p : H.primal.Walk u v, p.IsPath ∧
    r = ∑ z ∈ p.support.toFinset, indicator S z}
  have hne : costs.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have hlo : ∀ r ∈ costs, 0 ≤ r := by
    rintro r (rfl | ⟨p, hp, rfl⟩)
    · norm_num
    · exact sum_nonneg (fun z _ => hnonneg z)
  have hbd : BddBelow costs := ⟨0, hlo⟩
  change sInf costs = _
  split_ifs with hh
  · obtain ⟨huS, hvS, hr⟩ := hh
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have huJ : u ∈ (H.induce (H.vertices \ S)).vertices :=
      mem_inter.mpr ⟨hu, mem_sdiff.mpr ⟨hu, huS⟩⟩
    have hzsum : (∑ z ∈ (p.mapLe (H.primal_induce_le _)).support.toFinset,
        indicator S z) = 0 := by
      rw [SimpleGraph.Walk.support_mapLe_eq_support]
      apply sum_eq_zero
      intro z hz
      have hzJ := (H.induce (H.vertices \ S)).walk_vertices p huJ z (List.mem_toFinset.mp hz)
      exact if_neg (mem_sdiff.mp (mem_inter.mp hzJ).2).2
    apply le_antisymm
    · exact csInf_le hbd (Set.mem_insert_of_mem 1
        ⟨p.mapLe (H.primal_induce_le _), hp.mapLe _, hzsum.symm⟩)
    · exact le_csInf hne hlo
  · apply le_antisymm
    · exact csInf_le hbd (Set.mem_insert _ _)
    · refine le_csInf hne ?_
      rintro r (rfl | ⟨p, hp, rfl⟩)
      · exact le_rfl
      · by_contra hlt
        have hav : ∀ z ∈ p.support, z ∉ S := by
          intro z hz hzS
          have hsingle := single_le_sum (fun z _ => hnonneg z) (List.mem_toFinset.mpr hz)
          rw [indicator, if_pos hzS] at hsingle
          exact hlt hsingle
        apply hh
        refine ⟨hav u p.start_mem_support, hav v p.end_mem_support, ?_⟩
        exact H.walk_reachable_induce p (fun z hz =>
          mem_sdiff.mpr ⟨H.walk_vertices p hu z hz, hav z hz⟩)

theorem edgeDistance_indicator (H : Hypergraph) (S : Finset ℕ) {e f : ℕ}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) :
    H.edgeDistance (indicator S) e f =
      if ∃ u ∈ H.edge e, ∃ v ∈ H.edge f,
        u ∉ S ∧ v ∉ S ∧ (H.induce (H.vertices \ S)).primal.Reachable u v
      then 0 else 1 := by
  obtain ⟨u₀, hu₀⟩ := H.edge_nonempty e he
  obtain ⟨v₀, hv₀⟩ := H.edge_nonempty f hf
  have hne : {r | ∃ u ∈ H.edge e, ∃ v ∈ H.edge f,
      r = H.vertexDistance (indicator S) u v}.Nonempty := ⟨_, u₀, hu₀, v₀, hv₀, rfl⟩
  have hlo : ∀ r ∈ {r | ∃ u ∈ H.edge e, ∃ v ∈ H.edge f,
      r = H.vertexDistance (indicator S) u v}, 0 ≤ r := by
    rintro r ⟨u, hu, v, hv, rfl⟩
    rw [H.vertexDistance_indicator S (H.edge_subset e he hu) (H.edge_subset f hf hv)]
    split_ifs <;> norm_num
  unfold edgeDistance
  split_ifs with hh
  · obtain ⟨u, hu, v, hv, huv⟩ := hh
    apply le_antisymm
    · refine csInf_le ⟨0, hlo⟩ ⟨u, hu, v, hv, ?_⟩
      rw [H.vertexDistance_indicator S (H.edge_subset e he hu) (H.edge_subset f hf hv), if_pos huv]
    · exact le_csInf hne hlo
  · have hone : ∀ u ∈ H.edge e, ∀ v ∈ H.edge f, H.vertexDistance (indicator S) u v = 1 := by
      intro u hu v hv
      rw [H.vertexDistance_indicator S (H.edge_subset e he hu) (H.edge_subset f hf hv)]
      exact if_neg (fun h => hh ⟨u, hu, v, hv, h⟩)
    apply le_antisymm
    · exact csInf_le ⟨0, hlo⟩ ⟨u₀, hu₀, v₀, hv₀, (hone u₀ hu₀ v₀ hv₀).symm⟩
    · refine le_csInf hne ?_
      rintro r ⟨u, hu, v, hv, rfl⟩
      rw [hone u hu v hv]

/-- Disjoint union of a family of graphs, retaining the component index. -/
def forestGraph {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Sigma V) where
  Adj a b := ∃ h : a.1 = b.1, (G a.1).Adj a.2 (h.symm ▸ b.2)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, hab⟩
    cases h
    exact ⟨rfl, hab.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ ⟨h, ha⟩
    exact (G i).loopless.irrefl a ha⟩

def forestFiberIso {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) (i : I) :
    ((forestGraph G).induce {a | a.1 = i}) ≃g G i where
  toFun a := a.property ▸ a.val.2
  invFun a := ⟨⟨i, a⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, a⟩, h⟩; cases h; rfl
  right_inv := by intro a; rfl
  map_rel_iff' := by
    rintro ⟨⟨j, a⟩, ha⟩ ⟨⟨k, b⟩, hb⟩
    cases ha
    cases hb
    change (G j).Adj a b ↔ ∃ h : j = j, (G j).Adj a (h.symm ▸ b)
    simp

theorem forest_acyclic {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i))
    (hG : ∀ i, (G i).IsAcyclic) : (forestGraph G).IsAcyclic := by
  have hsupp : ∀ {a b : Sigma V} (p : (forestGraph G).Walk a b),
      ∀ z ∈ p.support, z.1 = a.1 := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      intro z hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · rfl
      · exact (ih z hz).trans hab.choose.symm
  intro a p hp
  let q := p.induce {z : Sigma V | z.1 = a.1} (hsupp p)
  have hq : q.IsCycle := by
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (f := (SimpleGraph.Embedding.induce {z : Sigma V | z.1 = a.1}).toHom)
      (by intro a b h; exact Subtype.ext h)).mp
    have heq : q.map (SimpleGraph.Embedding.induce {z : Sigma V | z.1 = a.1}).toHom = p :=
      SimpleGraph.Walk.map_induce p _
    rw [heq]
    exact hp
  exact hG a.1 _ (hq.map (f := (forestFiberIso G a.1).toHom)
    (forestFiberIso G a.1).injective)

theorem component_mem_iff_reachable (H : Hypergraph) {K : Finset ℕ}
    (hK : K ∈ H.components) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ H.vertices) :
    v ∈ K ↔ H.primal.Reachable u v := by
  obtain ⟨hKV, a, ha, hr⟩ := mem_filter.mp hK
  have hsub : K ⊆ H.vertices := mem_powerset.mp hKV
  have hau := (hr u (hsub hu)).mp hu
  constructor
  · intro hvK
    exact hau.symm.trans ((hr v hv).mp hvK)
  · intro huv
    exact (hr v hv).mpr (hau.trans huv)

theorem exists_component_of_mem (H : Hypergraph) {u : ℕ} (hu : u ∈ H.vertices) :
    ∃ K ∈ H.components, u ∈ K := by
  let K := H.vertices.filter (fun v => H.primal.Reachable u v)
  have huK : u ∈ K := mem_filter.mpr ⟨hu, .rfl⟩
  refine ⟨K, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), u, huK, ?_⟩, huK⟩
  intro v hv
  simp only [K, mem_filter, hv, true_and]

/-- Every surviving vertex of an edge lies in the same residual component. -/
theorem edgeDistance_indicator_component (H : Hypergraph) (S : Finset ℕ)
    {e f u : ℕ} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hue : u ∈ H.edge e)
    {K : Finset ℕ} (hK : K ∈ (H.induce (H.vertices \ S)).components) (huK : u ∈ K) :
    H.edgeDistance (indicator S) e f = if ¬ Disjoint (H.edge f) K then 0 else 1 := by
  have hsub : K ⊆ (H.induce (H.vertices \ S)).vertices :=
    mem_powerset.mp (mem_filter.mp hK).1
  have huW := (mem_inter.mp (hsub huK)).2
  have hiff : (∃ a ∈ H.edge e, ∃ b ∈ H.edge f,
      a ∉ S ∧ b ∉ S ∧ (H.induce (H.vertices \ S)).primal.Reachable a b) ↔
      ¬ Disjoint (H.edge f) K := by
    constructor
    · rintro ⟨a, hae, b, hbf, haS, hbS, hab⟩
      have haW : a ∈ H.vertices \ S := mem_sdiff.mpr ⟨H.edge_subset e he hae, haS⟩
      have hua : (H.induce (H.vertices \ S)).primal.Reachable u a := by
        by_cases h : u = a
        · subst a; exact .rfl
        · exact ((H.primal_induce_adj _ huW haW).mpr ⟨h, e, he, hue, hae⟩).reachable
      have hbV := H.edge_subset f hf hbf
      have hbJ : b ∈ (H.induce (H.vertices \ S)).vertices :=
        mem_inter.mpr ⟨hbV, mem_sdiff.mpr ⟨hbV, hbS⟩⟩
      have hbK := ((H.induce (H.vertices \ S)).component_mem_iff_reachable hK huK hbJ).mpr
        (hua.trans hab)
      exact not_disjoint_iff.mpr ⟨b, hbf, hbK⟩
    · intro hmeet
      obtain ⟨b, hbf, hbK⟩ := not_disjoint_iff.mp hmeet
      have hbJ := hsub hbK
      exact ⟨u, hue, b, hbf, (mem_sdiff.mp huW).2,
        (mem_sdiff.mp (mem_inter.mp hbJ).2).2,
        ((H.induce (H.vertices \ S)).component_mem_iff_reachable hK huK hbJ).mp hbK⟩
  rw [H.edgeDistance_indicator S he hf]
  simp only [hiff]

end Hypergraph
end Paper


