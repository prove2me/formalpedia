-- Prove2me | Definitions.hex_d3.hex_7f.Def_SparseIncidenceHom_Lanzinger_Rounding2
-- name    : SparseIncidenceHom_Lanzinger_Rounding2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:42:45.840241+00:00
-- url     : https://prove2.me/theorems/d37f1a25-460d-4c07-9c10-b832b1d4f36e
-- title:
--   Lanzinger formalization: weighted paths, threshold separation, two-terminal rounding
-- statement:
--   Files RoundingPaths, RoundingSeparation and TwoTerminalRounding: path lemmas for the vertex-weighted distance, separation of a ball from the rest of the primal graph by a threshold layer, and the two-terminal rounding of a fractional separator into an integral separator of controlled fractional cover cost.
--
--   **Formalization Note** Supporting library module (definitions together with proofs).
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file(s) Paper/{RoundingPaths, RoundingSeparation, TwoTerminalRounding}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_94.hex_c9.Def_SparseIncidenceHom_Lanzinger_Rounding1
import Mathlib.Combinatorics.SimpleGraph.Metric

-- ===== from Paper/RoundingPaths.lean =====
section

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

theorem shortest_path_prefix_distance {G : SimpleGraph ℕ} {u v : ℕ}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have ht := G.dist_le (p.take i)
  have hd := G.dist_le (p.drop i)
  have htri := (p.take i).reachable.dist_triangle_left v
  rw [SimpleGraph.Walk.take_length, min_eq_left hi] at ht
  rw [SimpleGraph.Walk.drop_length] at hd
  omega

/-- A shortest unweighted path contains at most two vertices of any clique. -/
theorem shortest_path_clique_card_le_two {G : SimpleGraph ℕ} {u v : ℕ}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (S : Finset ℕ)
    (hS : ∀ z ∈ S, z ∈ p.support)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) : S.card ≤ 2 := by
  have hinj : Set.InjOn (G.dist u) (↑S : Set ℕ) := by
    intro a ha b hb heq
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hS a ha)
    obtain ⟨j, hj, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hS b hb)
    have hdi := shortest_path_prefix_distance p hp hil
    have hdj := shortest_path_prefix_distance p hp hjl
    rw [hi] at hdi
    rw [hj] at hdj
    have hij : i = j := by omega
    exact hi.symm.trans ((congrArg p.getVert hij).trans hj)
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := S.exists_min_image (G.dist u) hne
    have hmap : Set.MapsTo (G.dist u) (↑S : Set ℕ)
        (↑(Finset.Icc (G.dist u a) (G.dist u a + 1)) : Set ℕ) := by
      intro b hb
      apply mem_Icc.mpr
      refine ⟨hmin b hb, ?_⟩
      by_cases hab : a = b
      · subst b
        omega
      · have hadj := hclique a ha b hb hab
        have ht := hadj.reachable.dist_triangle_right u
        rw [G.dist_eq_one_iff_adj.mpr hadj] at ht
        exact ht
    have := card_le_card_of_injOn (G.dist u) hmap hinj
    simp only [Nat.card_Icc] at this
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A demand restricted to a smaller vertex set has no larger cover cost. -/
theorem restrictDemand_cost_mono (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) {A B : Finset ℕ} (hAB : A ⊆ B) :
    H.coverCost (restrictDemand x A) ≤ H.coverCost (restrictDemand x B) := by
  apply H.coverCost_mono
  intro v hv
  by_cases ha : v ∈ A
  · simp [restrictDemand, ha, hAB ha]
  · simp only [restrictDemand, if_neg ha]
    split_ifs <;> first | exact hx v hv | exact le_rfl

theorem restrictDemand_cost_le (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) (A : Finset ℕ) :
    H.coverCost (restrictDemand x A) ≤ H.coverCost x := by
  apply H.coverCost_mono
  intro v hv
  dsimp [restrictDemand]
  split_ifs <;> first | exact le_rfl | exact hx v hv

/-- Counting how many vertices of a set any edge can cover. -/
theorem demand_sum_le_card_bound_mul_coverCost (H : Hypergraph) (x : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ H.vertices) {n : ℕ}
    (hn : ∀ e ∈ H.edges, (S ∩ H.edge e).card ≤ n) :
    (∑ v ∈ S, x v) ≤ n * H.coverCost (restrictDemand x S) := by
  by_cases hn0 : n = 0
  · subst n
    have hempty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨e, he, hve⟩ := H.no_isolated v (hS hv)
      have hpos : 0 < (S ∩ H.edge e).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hve⟩⟩
      have := hn e he
      omega
    simp [hempty]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [← div_le_iff₀' hnpos]
  apply H.le_coverCost
  intro y hy
  rw [div_le_iff₀' hnpos]
  have hs : (∑ v ∈ S, x v) ≤ ∑ v ∈ S, ∑ e ∈ H.edges.filter (fun e => v ∈ H.edge e), y e := by
    apply sum_le_sum
    intro v hv
    simpa [restrictDemand, hv] using hy.2 v (hS hv)
  calc
    _ ≤ _ := hs
    _ = ∑ e ∈ H.edges, ((S ∩ H.edge e).card : ℝ) * y e := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [← sum_filter]
      simp [filter_mem_eq_inter, nsmul_eq_mul]
    _ ≤ ∑ e ∈ H.edges, (n : ℝ) * y e := by
      apply sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn e he) (hy.1 e he)
    _ = _ := by rw [mul_sum]

theorem restrictDemand_restrict_of_subset (x : ℕ → ℝ) {A B : Finset ℕ} (hAB : A ⊆ B) :
    restrictDemand (restrictDemand x B) A = restrictDemand x A := by
  funext v
  by_cases ha : v ∈ A
  · simp [restrictDemand, ha, hAB ha]
  · simp [restrictDemand, ha]

/-- Separated sets use disjoint families of covering edges. -/
theorem separated_restrictDemand_cost_add_le (H : Hypergraph) (x : ℕ → ℝ)
    (A B : Finset ℕ)
    (hsep : ∀ e ∈ H.edges, Disjoint (H.edge e) A ∨ Disjoint (H.edge e) B) :
    H.coverCost (restrictDemand x A) + H.coverCost (restrictDemand x B) ≤
      H.coverCost (restrictDemand x (A ∪ B)) := by
  let P : Bool → Finset ℕ := fun b => if b then B else A
  have hs : ∀ e ∈ H.edges, ∀ i ∈ (univ : Finset Bool), ∀ j ∈ (univ : Finset Bool),
      ¬ Disjoint (H.edge e) (P i) → ¬ Disjoint (H.edge e) (P j) → i = j := by
    intro e he i hi j hj hmi hmj
    have h := hsep e he
    cases i <;> cases j <;> simp_all [P] <;>
      rcases hsep e he with h | h <;> contradiction
  have h := H.sum_restrictDemand_cost_le univ P (restrictDemand x (A ∪ B)) hs
  simpa [P, restrictDemand_restrict_of_subset x (subset_union_left : A ⊆ A ∪ B),
    restrictDemand_restrict_of_subset x (subset_union_right : B ⊆ A ∪ B), add_comm] using h

theorem roundingBall_mono (H : Hypergraph) (x : ℕ → ℝ) (Q : Finset ℕ) (c : ℕ)
    {a b : ℝ} (hab : a ≤ b) : H.roundingBall x Q c a ⊆ H.roundingBall x Q c b := by
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.trans hab⟩

theorem shortest_induced_path_edge_card (H : Hypergraph) (Q : Finset ℕ) {u v : ℕ}
    (hu : u ∈ (H.induce Q).vertices) (p : (H.induce Q).primal.Walk u v)
    (hp : p.length = (H.induce Q).primal.dist u v) {S : Finset ℕ}
    (hS : ∀ z ∈ S, z ∈ p.support) {e : ℕ} (he : e ∈ H.edges) :
    (S ∩ H.edge e).card ≤ 2 := by
  apply shortest_path_clique_card_le_two p hp
  · intro z hz
    exact hS z (mem_inter.mp hz).1
  · intro a ha b hb hab
    have haQ := (mem_inter.mp ((H.induce Q).walk_vertices p hu a (hS a (mem_inter.mp ha).1))).2
    have hbQ := (mem_inter.mp ((H.induce Q).walk_vertices p hu b (hS b (mem_inter.mp hb).1))).2
    apply (H.primal_induce_adj Q haQ hbQ).2
    exact ⟨hab, e, he, (mem_inter.mp ha).2, (mem_inter.mp hb).2⟩

/-- The small-cover case can retain an entire connected component. -/
theorem induced_vertexDistance_le_two_coverCost (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ z ∈ H.vertices, 0 ≤ x z) (Q : Finset ℕ) {u v : ℕ}
    (hu : u ∈ (H.induce Q).vertices) (huv : (H.induce Q).primal.Reachable u v) :
    (H.induce Q).vertexDistance x u v ≤ 2 * H.coverCost x := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  have hS : p.support.toFinset ⊆ H.vertices := by
    intro z hz
    exact (mem_inter.mp ((H.induce Q).walk_vertices p hu z (List.mem_toFinset.mp hz))).1
  have hcard : ∀ e ∈ H.edges, (p.support.toFinset ∩ H.edge e).card ≤ 2 := by
    intro e he
    exact H.shortest_induced_path_edge_card Q hu p hp (fun _ hz => List.mem_toFinset.mp hz) he
  calc
    _ ≤ ∑ z ∈ p.support.toFinset, x z :=
      (H.induce Q).vertexDistance_le_walk (fun z hz => hx z (mem_inter.mp hz).1) hu p
    _ ≤ 2 * H.coverCost (restrictDemand x p.support.toFinset) := by
      simpa using H.demand_sum_le_card_bound_mul_coverCost x hS hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.restrictDemand_cost_le hx _) (by norm_num)

/-- The seed estimate for the repaired cut-off construction.
An unweighted shortest path suffices, since only a first exit is needed. -/
theorem roundingBall_seed (H : Hypergraph) {x : ℕ → ℝ}
    (hx : ∀ z ∈ H.vertices, 0 ≤ x z) (Q : Finset ℕ) {c : ℕ}
    (hc : c ∈ H.vertices ∩ Q) {s q : ℝ}
    (hq : ∀ z ∈ H.vertices ∩ Q, x z ≤ q)
    (hout : ∃ v, (H.induce Q).primal.Reachable c v ∧
      s < (H.induce Q).vertexDistance x c v) :
    (s - q) / 2 < H.coverCost (restrictDemand x (H.roundingBall x Q c s)) := by
  obtain ⟨v, hcv, hvd⟩ := hout
  obtain ⟨p, hp⟩ := hcv.exists_walk_length_eq_dist
  have he : ∃ i : ℕ, i ≤ p.length ∧ s < (H.induce Q).vertexDistance x c (p.getVert i) := by
    exact ⟨p.length, le_rfl, by simpa using hvd⟩
  let j := Nat.find he
  have hj := Nat.find_spec he
  change j ≤ p.length ∧ s < (H.induce Q).vertexDistance x c (p.getVert j) at hj
  let T := (p.take j).support.toFinset
  let S := T.erase (p.getVert j)
  have hT : ∀ z ∈ T, z ∈ p.support := by
    intro z hz
    have hz' : z ∈ (p.take j).support := List.mem_toFinset.mp hz
    rw [SimpleGraph.Walk.support_take] at hz'
    exact List.mem_of_mem_take hz'
  have hS : S ⊆ H.roundingBall x Q c s := by
    intro z hz
    obtain ⟨hzj, hzT⟩ := mem_erase.mp hz
    have hzQ := (H.induce Q).walk_vertices p hc z (hT z hzT)
    refine mem_filter.mpr ⟨hzQ, ?_⟩
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (List.mem_toFinset.mp hzT)
    rw [SimpleGraph.Walk.take_length, min_eq_left hj.1] at hkl
    rw [SimpleGraph.Walk.take_getVert, min_eq_right hkl] at hk
    have hkj : k < j := by
      have : k ≠ j := by intro h; subst k; exact hzj hk.symm
      omega
    have hmin := Nat.find_min he hkj
    have hkle : k ≤ p.length := hkl.trans hj.1
    rw [← hk]
    exact le_of_not_gt fun h => hmin ⟨hkle, h⟩
  have hSV : S ⊆ H.vertices := fun z hz => (mem_inter.mp (mem_filter.mp (hS hz)).1).1
  have hcard : ∀ e ∈ H.edges, (S ∩ H.edge e).card ≤ 2 := by
    intro e he
    exact H.shortest_induced_path_edge_card Q hc p hp (fun z hz => hT z (mem_erase.mp hz).2) he
  have hsum := H.demand_sum_le_card_bound_mul_coverCost x hSV hcard
  have hmono := H.restrictDemand_cost_mono hx hS
  have hjT : p.getVert j ∈ T := List.mem_toFinset.mpr (p.take j).end_mem_support
  have hsumT : (∑ z ∈ S, x z) + x (p.getVert j) = ∑ z ∈ T, x z := sum_erase_add T x hjT
  have hd := (H.induce Q).vertexDistance_le_walk (fun z hz => hx z (mem_inter.mp hz).1) hc (p.take j)
  have hqj := hq (p.getVert j) ((H.induce Q).walk_vertices p hc _ (p.getVert_mem_support j))
  change (H.induce Q).vertexDistance x c (p.getVert j) ≤ ∑ z ∈ T, x z at hd
  norm_num at hsum
  nlinarith [hj.2]

end Paper.Hypergraph
end

-- ===== from Paper/RoundingSeparation.lean =====
section

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

def IntegralSeparator (H : Hypergraph) (A B S : Finset ℕ) : Prop :=
  S ⊆ H.vertices ∧ ∀ a ∈ A \ S, ∀ b ∈ B \ S,
    ¬ (H.induce (H.vertices \ S)).primal.Reachable a b

/-- The residual components reached from the first terminal set. -/
def separatorRegion (H : Hypergraph) (A S : Finset ℕ) : Finset ℕ :=
  (H.vertices \ S).filter fun v => ∃ a ∈ A \ S,
    (H.induce (H.vertices \ S)).primal.Reachable a v

theorem separatorRegion_subset (H : Hypergraph) (A S : Finset ℕ) :
    H.separatorRegion A S ⊆ H.vertices \ S := filter_subset _ _

theorem terminals_subset_separatorRegion (H : Hypergraph) {A S : Finset ℕ}
    (hA : A ⊆ H.vertices) : A \ S ⊆ H.separatorRegion A S := by
  intro a ha
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩,
    a, ha, .rfl⟩

theorem separatorRegion_disjoint_terminals (H : Hypergraph) {A B S : Finset ℕ}
    (hsep : H.IntegralSeparator A B S) : Disjoint (H.separatorRegion A S) B := by
  apply disjoint_left.mpr
  intro b hb hbB
  obtain ⟨hbV, a, ha, hab⟩ := mem_filter.mp hb
  exact hsep.2 a ha b (mem_sdiff.mpr ⟨hbB, (mem_sdiff.mp hbV).2⟩) hab

theorem separatorRegion_closed (H : Hypergraph) (A S : Finset ℕ) {u v : ℕ}
    (hu : u ∈ H.separatorRegion A S) (hv : v ∈ H.vertices \ S)
    (huv : H.primal.Adj u v) : v ∈ H.separatorRegion A S := by
  obtain ⟨huV, a, ha, hau⟩ := mem_filter.mp hu
  have hadj := (H.primal_induce_adj (H.vertices \ S) huV hv).mpr huv
  exact mem_filter.mpr ⟨hv, a, ha, hau.trans hadj.reachable⟩

theorem separatorRegion_no_crossing_edge (H : Hypergraph) (A S : Finset ℕ)
    {e : ℕ} (he : e ∈ H.edges) :
    Disjoint (H.edge e) (H.separatorRegion A S) ∨
      Disjoint (H.edge e) (H.vertices \ (H.separatorRegion A S ∪ S)) := by
  by_contra hn
  obtain ⟨hu, hv⟩ := not_or.mp hn
  obtain ⟨u, hue, huP⟩ := not_disjoint_iff.mp hu
  obtain ⟨v, hve, hvP⟩ := not_disjoint_iff.mp hv
  have hv := mem_sdiff.mp hvP
  have hnP : v ∉ H.separatorRegion A S := fun h => hv.2 (mem_union_left _ h)
  have hnS : v ∉ S := fun h => hv.2 (mem_union_right _ h)
  have huv : u ≠ v := by intro h; subst v; exact hnP huP
  exact hnP (H.separatorRegion_closed A S huP (mem_sdiff.mpr ⟨hv.1, hnS⟩)
    ⟨huv, e, he, hue, hve⟩)

/-- Fractional separation forces integral separation after zero-demand vertices
are retained. This also discharges the empty-support branch of rounding. -/
theorem support_integralSeparator (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hx : H.FractionalSeparator A B x) :
    H.IntegralSeparator A B (H.vertices.filter fun v => x v ≠ 0) := by
  let S := H.vertices.filter fun v => x v ≠ 0
  refine ⟨filter_subset _ _, ?_⟩
  intro a ha b hb hab
  obtain ⟨p⟩ := hab
  have haV := hA (mem_sdiff.mp ha).1
  have haJ : a ∈ (H.induce (H.vertices \ S)).vertices :=
    mem_inter.mpr ⟨haV, mem_sdiff.mpr ⟨haV, (mem_sdiff.mp ha).2⟩⟩
  have hcost : (∑ v ∈ (p.mapLe (H.primal_induce_le _)).support.toFinset, x v) = 0 := by
    rw [SimpleGraph.Walk.support_mapLe_eq_support]
    apply sum_eq_zero
    intro v hv
    have hvJ := (H.induce (H.vertices \ S)).walk_vertices p haJ v (List.mem_toFinset.mp hv)
    have hnS := (mem_sdiff.mp (mem_inter.mp hvJ).2).2
    by_contra h
    exact hnS (mem_filter.mpr ⟨(mem_inter.mp hvJ).1, h⟩)
  have hd := H.vertexDistance_le_walk (fun v hv => (hx.1 v hv).1) haV
    (p.mapLe (H.primal_induce_le _))
  have hl := hx.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  rw [hcost] at hd
  linarith

theorem vertexDistance_congr_on_vertices (H : Hypergraph) {x y : ℕ → ℝ}
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) (hxy : ∀ v ∈ H.vertices, x v = y v)
    {u v : ℕ} (hu : u ∈ H.vertices) : H.vertexDistance x u v = H.vertexDistance y u v := by
  apply le_antisymm (H.vertexDistance_mono hx (fun z hz => (hxy z hz).le) hu)
  apply H.vertexDistance_mono (fun z hz => by rw [← hxy z hz]; exact hx z hz)
    (fun z hz => (hxy z hz).symm.le) hu

theorem fractionalSeparator_congr (H : Hypergraph) {A B : Finset ℕ} {x y : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hx : H.FractionalSeparator A B x)
    (hxy : ∀ v ∈ H.vertices, x v = y v) : H.FractionalSeparator A B y := by
  constructor
  · intro v hv
    rw [← hxy v hv]
    exact hx.1 v hv
  · intro u hu v hv
    rw [← H.vertexDistance_congr_on_vertices (fun z hz => (hx.1 z hz).1) hxy (hA hu)]
    exact hx.2 u hu v hv

/-- Ambient and induced cover costs agree after restricting the demand. -/
theorem coverCost_induce_restrictDemand (H : Hypergraph) (z : ℕ → ℝ) (Q : Finset ℕ) :
    (H.induce Q).coverCost z = H.coverCost (restrictDemand z Q) := by
  apply le_antisymm
  · apply H.le_coverCost
    intro y hy
    have hy' : (H.induce Q).Cover z y := by
      refine ⟨fun e he => hy.1 e (mem_filter.mp he).1, ?_⟩
      intro v hv
      rw [H.incident_edges_induce (mem_inter.mp hv).2]
      simpa [restrictDemand, (mem_inter.mp hv).2] using hy.2 v (mem_inter.mp hv).1
    exact ((H.induce Q).coverCost_le hy').trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ => hy.1 e he))
  · apply (H.induce Q).le_coverCost
    intro y hy
    let y' := fun e => if e ∈ (H.induce Q).edges then y e else 0
    have hy0 : ∀ e, 0 ≤ y' e := by
      intro e
      dsimp [y']
      split_ifs with he
      · exact hy.1 e he
      · exact le_rfl
    have hy' : H.Cover (restrictDemand z Q) y' := by
      refine ⟨fun e _ => hy0 e, ?_⟩
      intro v hv
      by_cases hvQ : v ∈ Q
      · have h := hy.2 v (mem_inter.mpr ⟨hv, hvQ⟩)
        rw [← H.incident_edges_induce hvQ]
        simp only [restrictDemand, if_pos hvQ]
        convert h using 1
        apply sum_congr rfl
        intro e he
        simp [y', (mem_filter.mp he).1]
      · simp only [restrictDemand, if_neg hvQ]
        exact sum_nonneg fun e _ => hy0 e
    apply (H.coverCost_le hy').trans_eq
    dsimp [y']
    rw [← sum_filter]
    congr 1
    ext e
    simp [induce]

end Paper.Hypergraph
end

-- ===== from Paper/TwoTerminalRounding.lean =====
section

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

def twoTerminalFactor (H : Hypergraph) (R : Finset ℕ) : ℝ :=
  min (8 + 4 * Real.log ((H.induce R).independenceNumber : ℝ)) (6 * (H.degeneracy : ℝ))

/-- The existence statement of Theorem 4.1, proved by `twoTerminal_rounding`
in `RoundingComplete.lean`. -/
def TwoTerminalRounding : Prop :=
  ∀ (H : Hypergraph) (A B : Finset ℕ) (x : ℕ → ℝ),
    A ⊆ H.vertices → B ⊆ H.vertices → H.FractionalSeparator A B x →
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralSeparator A B S ∧
      H.setCoverCost S ≤ H.twoTerminalFactor (H.vertices.filter (fun v => x v ≠ 0)) * H.coverCost x

theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn

theorem log_nat_mono {m n : ℕ} (hmn : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  by_cases hm : m = 0
  · simpa [hm] using log_nat_nonneg n
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast hmn)

theorem twoTerminalFactor_nonneg (H : Hypergraph) (R : Finset ℕ) : 0 ≤ H.twoTerminalFactor R := by
  apply le_min
  · have := log_nat_nonneg (H.induce R).independenceNumber
    linarith
  · positivity

theorem independenceNumber_induce_mono (H : Hypergraph) {U W : Finset ℕ} (hUW : U ⊆ W) :
    (H.induce U).independenceNumber ≤ (H.induce W).independenceNumber := by
  have h := ((H.induce W).structure_hereditary U).2
  rwa [H.induce_induce, inter_eq_right.mpr hUW] at h

theorem twoTerminalFactor_induce_le (H : Hypergraph) (Q : Finset ℕ) {R T : Finset ℕ}
    (hTR : T ⊆ R) : (H.induce Q).twoTerminalFactor T ≤ H.twoTerminalFactor R := by
  apply min_le_min
  · rw [H.induce_induce]
    have h := log_nat_mono (H.independenceNumber_induce_mono (inter_subset_right.trans hTR : Q ∩ T ⊆ R))
    linarith
  · have h : ((H.induce Q).degeneracy : ℝ) ≤ H.degeneracy := by
      exact_mod_cast (H.structure_hereditary Q).1
    linarith

/-- Apply two-terminal rounding in an induced hypergraph while charging costs
and structural factors to the original hypergraph. -/
theorem twoTerminalRounding_induced (round : TwoTerminalRounding) (H : Hypergraph)
    (Q : Finset ℕ) (x : ℕ → ℝ) (A B : Finset ℕ) (z : ℕ → ℝ)
    (hA : A ⊆ (H.induce Q).vertices) (hB : B ⊆ (H.induce Q).vertices)
    (hz : (H.induce Q).FractionalSeparator A B z)
    (hsupp : ∀ v ∈ (H.induce Q).vertices, z v ≠ 0 → x v ≠ 0) :
    ∃ S ⊆ (H.induce Q).vertices.filter (fun v => z v ≠ 0),
      (H.induce Q).IntegralSeparator A B S ∧
      H.setCoverCost S ≤ H.twoTerminalFactor (H.vertices.filter (fun v => x v ≠ 0)) *
        (H.induce Q).coverCost z := by
  obtain ⟨S, hS, hsep, hcost⟩ := round (H.induce Q) A B z hA hB hz
  have hSQ : S ⊆ Q := fun v hv => (mem_inter.mp (mem_filter.mp (hS hv)).1).2
  have hs : (H.induce Q).vertices.filter (fun v => z v ≠ 0) ⊆
      H.vertices.filter (fun v => x v ≠ 0) := by
    intro v hv
    obtain ⟨hv, hzv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).1, hsupp v hv hzv⟩
  refine ⟨S, hS, hsep, ?_⟩
  rw [H.cover_restriction hSQ] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_right (H.twoTerminalFactor_induce_le Q hs)
    ((H.induce Q).coverCost_nonneg z))

theorem demand_le_vertexDistance (H : Hypergraph) {x : ℕ → ℝ} (hx : H.UnitDemand x)
    {u v : ℕ} (hu : u ∈ H.vertices) (hv : v ∈ H.vertices) :
    x v ≤ H.vertexDistance x u v := by
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact (hx v hv).2
  · apply single_le_sum
    · intro z hz
      exact (hx z (H.walk_vertices p hu z (List.mem_toFinset.mp hz))).1
    · exact List.mem_toFinset.mpr p.end_mem_support

/-- Distances from a terminal set, without adding artificial vertices. -/
theorem twoTerminal_distance_labels (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hx : H.FractionalSeparator A B x) :
    ∃ d : ℕ → ℝ,
      (∀ v ∈ H.vertices, x v ≤ d v ∧ d v ≤ 1) ∧
      (∀ v ∈ A, d v ≤ x v) ∧
      (∀ v ∈ B, 1 ≤ d v) ∧
      (∀ u ∈ H.vertices, ∀ v ∈ H.vertices, H.primal.Adj u v → d v ≤ d u + x v) := by
  by_cases hne : A.Nonempty
  swap
  · refine ⟨fun _ => 1, (fun v hv => ⟨(hx.1 v hv).2, le_rfl⟩), ?_, (fun _ _ => le_rfl), ?_⟩
    · intro v hv
      exact (hne ⟨v, hv⟩).elim
    · intro u hu v hv huv
      have := (hx.1 v hv).1
      linarith
  let d := fun v => A.inf' hne (fun a => H.vertexDistance x a v)
  have hn : ∀ v ∈ H.vertices, 0 ≤ x v := fun v hv => (hx.1 v hv).1
  have hle : ∀ a ∈ A, ∀ v, d v ≤ H.vertexDistance x a v := by
    intro a ha v
    exact inf'_le _ ha
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro v hv
    constructor
    · apply le_inf'
      intro a ha
      exact H.demand_le_vertexDistance hx.1 (hA ha) hv
    · obtain ⟨a, ha⟩ := hne
      exact (hle a ha v).trans (H.vertexDistance_le_one hn (hA ha))
  · intro a ha
    exact (hle a ha a).trans (H.vertexDistance_self_le hn (hA ha))
  · intro b hb
    apply le_inf'
    intro a ha
    exact hx.2 a ha b hb
  · intro u hu v hv huv
    suffices h : d v - x v ≤ d u by linarith
    apply le_inf'
    intro a ha
    have h := (hle a ha v).trans (H.vertexDistance_step hn (hA ha) hv huv)
    linarith

/-- The interval separator used in Section 4. -/
def levelSeparator (H : Hypergraph) (x d : ℕ → ℝ) (r : ℝ) : Finset ℕ :=
  H.vertices.filter fun v => x v ≠ 0 ∧ d v - x v ≤ r ∧ r ≤ d v

theorem levelSeparator_subset_support (H : Hypergraph) (x d : ℕ → ℝ) (r : ℝ) :
    H.levelSeparator x d r ⊆ H.vertices.filter (fun v => x v ≠ 0) := by
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩

/-- Observation 4.4 for interior levels, which suffice for averaging. -/
theorem levelSeparator_integral (H : Hypergraph) {A B : Finset ℕ} {x d : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hB : B ⊆ H.vertices)
    (ha : ∀ v ∈ A, d v ≤ x v) (hb : ∀ v ∈ B, 1 ≤ d v)
    (hstep : ∀ u ∈ H.vertices, ∀ v ∈ H.vertices, H.primal.Adj u v → d v ≤ d u + x v)
    {r : ℝ} (hr : 0 < r ∧ r < 1) : H.IntegralSeparator A B (H.levelSeparator x d r) := by
  let S := H.levelSeparator x d r
  have hlow : ∀ v ∈ A \ S, d v < r := by
    intro v hv
    have hvA := (mem_sdiff.mp hv).1
    have hvout := (mem_sdiff.mp hv).2
    by_contra h
    have hd : r ≤ d v := le_of_not_gt h
    have hxa := ha v hvA
    have hxv : x v ≠ 0 := by intro h0; rw [h0] at hxa; linarith [hr.1]
    exact hvout (mem_filter.mpr ⟨hA hvA, hxv, by linarith [hr.1], hd⟩)
  refine ⟨filter_subset _ _, ?_⟩
  intro u hu v hv huv
  let J := H.induce (H.vertices \ S)
  have huJ : u ∈ J.vertices := mem_inter.mpr ⟨hA (mem_sdiff.mp hu).1,
    mem_sdiff.mpr ⟨hA (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩⟩
  have hclosed : ∀ a ∈ J.vertices.filter (fun w => d w < r), ∀ b ∈ J.vertices,
      J.primal.Adj a b → b ∈ J.vertices.filter (fun w => d w < r) := by
    intro a ha b hb hab
    apply mem_filter.mpr ⟨hb, ?_⟩
    have ha' := mem_filter.mp ha
    have hadj := H.primal_induce_le (H.vertices \ S) hab
    have hds := hstep a (mem_inter.mp ha'.1).1 b (mem_inter.mp hb).1 hadj
    by_contra h
    have hrd : r ≤ d b := le_of_not_gt h
    have hxb : x b ≠ 0 := by intro h0; rw [h0] at hds; linarith
    exact (mem_sdiff.mp (mem_inter.mp hb).2).2
      (mem_filter.mpr ⟨(mem_inter.mp hb).1, hxb, by linarith, hrd⟩)
  have hvlow : v ∈ J.vertices.filter (fun w => d w < r) := by
    -- Propagate the strict lower level along a surviving path.
    obtain ⟨p⟩ := huv
    have hstart : d u < r := hlow u hu
    suffices h : d v < r from mem_filter.mpr
      ⟨mem_inter.mpr ⟨hB (mem_sdiff.mp hv).1,
        mem_sdiff.mpr ⟨hB (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩⟩, h⟩
    clear hu hlow hv
    induction p with
    | nil => exact hstart
    | @cons a b v hab p ih =>
      have hbJ := J.walk_vertices (.cons hab p) huJ b (by simp)
      have hbLow := hclosed a (mem_filter.mpr ⟨huJ, hstart⟩) b hbJ hab
      exact ih hbJ (mem_filter.mp hbLow).2
  have hlarge := hb v (mem_sdiff.mp hv).1
  have := (mem_filter.mp hvlow).2
  linarith [hr.2]

/-- Observation 4.3 follows by taking the smallest distance on an edge. -/
theorem edge_intervals_common_point (H : Hypergraph) {x d : ℕ → ℝ}
    (hstep : ∀ u ∈ H.vertices, ∀ v ∈ H.vertices, H.primal.Adj u v → d v ≤ d u + x v)
    (hx : ∀ v ∈ H.vertices, 0 ≤ x v) {e : ℕ} (he : e ∈ H.edges) :
    ∃ q : ℝ, ∀ v ∈ H.edge e, d v - x v ≤ q ∧ q ≤ d v := by
  obtain ⟨u, hu, hmin⟩ := (H.edge e).exists_min_image d (H.edge_nonempty e he)
  refine ⟨d u, ?_⟩
  intro v hv
  refine ⟨?_, hmin v hv⟩
  by_cases huv : u = v
  · subst v
    have := hx u (H.edge_subset e he hu)
    linarith
  · have h := hstep u (H.edge_subset e he hu) v (H.edge_subset e he hv) ⟨huv, e, he, hu, hv⟩
    linarith

end Paper.Hypergraph
end


