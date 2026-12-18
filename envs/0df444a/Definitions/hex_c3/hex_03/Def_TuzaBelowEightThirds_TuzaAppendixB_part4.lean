-- Prove2me | Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
-- name    : TuzaBelowEightThirds_TuzaAppendixB_part4
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:44:21.771484+00:00
-- url     : https://prove2.me/theorems/c3039f40-ffa8-551b-8d8b-6e8f713cbb7d
-- title:
--   Greedy page grouping, singleton-page packing, Q_L partition, and residual/page cover sets (Appendix B, part 4/5)
-- statement:
--   This module implements the greedy grouping algorithm on single-source free pages, establishes the edge-disjointness of singleton-group pages, partitions $Q_L$ into private, safe, and root classes, and defines the initial building blocks of the residual and page triangle covers in Appendix B.
--
--   - **Greedy grouping algorithm and specification:** Using `sideSources`, `sideDeg`, and `activeSides` to track remaining incidence degrees of unoccupied blue sides among single sources, the module defines the record `PageGroup` (a center blue side and its assigned finset of sources), `groupUnion`, and the terminating recursion `greedyGroupsAux` / `greedyGroups`, which repeatedly removes a blue side of maximum remaining degree together with all incident single sources. `IsGreedySpec` and `greedyGroups_spec` verify partition coverage, pairwise disjointness, center distinctness, and stepwise degree maximality.
--   - **Group classes and singleton packing:** `groupCenters` ($Y$) collects all chosen group centers; `singletonGroups`, `size3Groups`, and `size24Groups` classify groups by size ($1$, $3$, and $2$ or $\ge 4$); `Q_L` collects the sources in singleton groups; and `L_pages` collects their unique free pages, proved by `Q_L_pages_pairwise_disjoint` and `L_pages_packing` to form a triangle packing in $H$ of size $|Q_L|$.
--   - **Partition of $Q_L$:** Together with `pairedRootsB` and `unpairedRootsB`, the module defines `Q_L_priv` (private sources in $Q_L$), `H_L` (their distinct hinge edges, satisfying $|H_L| \le |Q_L^{\mathrm{priv}}|$), `Q_L_safe` (nonprivate sources in $Q_L$ whose wing triangles avoid unpaired roots), and `Q_L_root` (remaining nonprivate sources in $Q_L$), establishing the exact three-way partition identity $|Q_L| = |Q_L^{\mathrm{priv}}| + |Q_L^{\mathrm{safe}}| + |Q_L^{\mathrm{root}}|$.
--   - **Cover primitives:** `blueEdgesP`, `repeatedBases`, and `E_res` assemble the residual cover $E(A) \cup E_{\mathrm{blue}}(P) \cup B_h \cup Y$, while `candApices` (fixing 1 apex on $Q_L$ and 2 distinct apices on $Q_{\ge 2}$), `deltaEdges` ($\Delta_q = \{zx\} \cap E(G)$), `omittedSources`, and `omittedGates` prepare the construction of the page cover.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


theorem hingeEdgeSet_subset_edgeFinset_of_private {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {lt : LexTriple G} {q : Finset V} (hpriv : IsPrivateSource lt q) :
    hingeEdgeSet lt q ⊆ G.edgeFinset := by
  obtain ⟨_, J, hJ, hcs⟩ := hpriv
  obtain ⟨_, _, b, z, x, _, _, _, _, _, hzx, _, _, _, _, hapex, _, hfree, _, hJ'_chk, _, _, _⟩ :=
    one_gate_private_exists hJ hcs
  rw [hingeEdgeSet_eq_singleton hapex hfree]
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  have hJ'_G : G.IsNClique 3 ({b, z, x} : Finset V) := (isNClique_deleteEdges_iff.mp hJ'_chk.1).1
  exact triEdges_subset_edgeFinset_of_isNClique hJ'_G
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩)

/-- Sources in `S` whose unique free page contains the blue side `e`. -/
def sideSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) (e : Sym2 V) : Finset (Finset V) :=
  S.filter (fun q => e ∈ singleSides lt q)

/-- Remaining degree of side `e` among single sources in `S`. -/
def sideDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) (e : Sym2 V) : ℕ :=
  (sideSources lt S e).card

/-- All blue sides appearing on unique free pages of single sources in `S`. -/
def activeSides {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) : Finset (Sym2 V) :=
  S.biUnion (singleSides lt)

theorem activeSides_nonempty {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ singleSources lt) (hne : S.Nonempty) :
    (activeSides lt S).Nonempty := by
  obtain ⟨q, hqS⟩ := hne
  have h2 := card_singleSides (hS hqS)
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (singleSides lt q).card)
  exact ⟨e, Finset.mem_biUnion.mpr ⟨q, hqS, he⟩⟩

theorem sideDeg_pos_of_mem_activeSides {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} {e : Sym2 V} (he : e ∈ activeSides lt S) :
    0 < sideDeg lt S e := by
  obtain ⟨q, hqS, heq⟩ := Finset.mem_biUnion.mp he
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, heq⟩⟩

theorem sideDeg_eq_zero_of_notMem_activeSides {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} {e : Sym2 V} (he : e ∉ activeSides lt S) :
    sideDeg lt S e = 0 := by
  unfold sideDeg sideSources
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hqS heq
  exact he (Finset.mem_biUnion.mpr ⟨q, hqS, heq⟩)

theorem card_sdiff_sideSources_lt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} {e : Sym2 V} (he : e ∈ activeSides lt S) :
    (S \ sideSources lt S e).card < S.card := by
  have hsub : sideSources lt S e ⊆ S := Finset.filter_subset _ _
  have hpos : 0 < (sideSources lt S e).card := sideDeg_pos_of_mem_activeSides lt he
  have hle : (sideSources lt S e).card ≤ S.card := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  omega

/-- One group produced by greedy grouping on `singleSources`: a center blue side
and the finset of single sources assigned to that group. -/
structure PageGroup (V : Type*) where
  center : Sym2 V
  sources : Finset (Finset V)

/-- Union of all sources across a list of page groups. -/
def groupUnion (gs : List (PageGroup V)) : Finset (Finset V) :=
  gs.foldr (fun g acc => g.sources ∪ acc) ∅

@[simp]
theorem groupUnion_nil : groupUnion ([] : List (PageGroup V)) = ∅ := rfl

@[simp]
theorem groupUnion_cons (g : PageGroup V) (gs : List (PageGroup V)) :
    groupUnion (g :: gs) = g.sources ∪ groupUnion gs := rfl

theorem mem_groupUnion_iff {gs : List (PageGroup V)} {q : Finset V} :
    q ∈ groupUnion gs ↔ ∃ g ∈ gs, q ∈ g.sources := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    simp only [groupUnion_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hq | ⟨g', hg', hq⟩)
      · exact ⟨g, Or.inl rfl, hq⟩
      · exact ⟨g', Or.inr hg', hq⟩
    · rintro ⟨g', rfl | hg', hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨g', hg', hq⟩

theorem card_groupUnion_of_pairwise {gs : List (PageGroup V)}
    (hpw : gs.Pairwise (fun g₁ g₂ => Disjoint g₁.sources g₂.sources)) :
    (groupUnion gs).card = (gs.map (fun g => g.sources.card)).sum := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint g.sources (groupUnion rest) := by
      rw [Finset.disjoint_left]
      intro q hqg hqr
      obtain ⟨g', hg', hqg'⟩ := mem_groupUnion_iff.mp hqr
      exact Finset.disjoint_left.mp (hpw.1 g' hg') hqg hqg'
    rw [groupUnion_cons, Finset.card_union_of_disjoint hdisj, ih hpw.2,
      List.map_cons, List.sum_cons]

/-- Greedy grouping recursion on a subset `S ⊆ singleSources lt`: at each step,
if `S` is nonempty, pick a side `e` of maximum degree in `S`, extract the group
`⟨e, sideSources lt S e⟩`, and recurse on `S \ sideSources lt S e`. -/
noncomputable def greedyGroupsAux {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) (hS : S ⊆ singleSources lt) :
    List (PageGroup V) :=
  if hne : S.Nonempty then
    let hsides : (activeSides lt S).Nonempty := activeSides_nonempty lt hS hne
    let hex := Finset.exists_max_image (activeSides lt S) (sideDeg lt S) hsides
    let e := Classical.choose hex
    let grp := sideSources lt S e
    have he_mem : e ∈ activeSides lt S := (Classical.choose_spec hex).1
    have _hlt : (S \ grp).card < S.card := card_sdiff_sideSources_lt lt he_mem
    ⟨e, grp⟩ :: greedyGroupsAux lt (S \ grp) (Finset.sdiff_subset.trans hS)
  else
    []
termination_by S.card

/-- The ordered list of greedy page groups partitioning `singleSources lt`. -/
noncomputable def greedyGroups {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : List (PageGroup V) :=
  greedyGroupsAux lt (singleSources lt) Subset.rfl

/-- Complete structural specification of greedy grouping on `S ⊆ singleSources lt`. -/
structure IsGreedySpec {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) (gs : List (PageGroup V)) : Prop where
  union_eq : groupUnion gs = S
  pairwise_disjoint : gs.Pairwise (fun g₁ g₂ => Disjoint g₁.sources g₂.sources)
  nonempty_each : ∀ g ∈ gs, g.sources.Nonempty
  center_mem_each : ∀ g ∈ gs, ∀ q ∈ g.sources, g.center ∈ singleSides lt q
  centers_nodup : (gs.map PageGroup.center).Nodup
  step_spec : ∀ (i : ℕ) (hi : i < gs.length),
    let rem := groupUnion (gs.drop i)
    let g := gs[i]
    g.sources = sideSources lt rem g.center ∧
    ∀ e' : Sym2 V, sideDeg lt rem e' ≤ g.sources.card

theorem greedyGroupsAux_spec {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) (hS : S ⊆ singleSources lt) :
    IsGreedySpec lt S (greedyGroupsAux lt S hS) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    unfold greedyGroupsAux
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte]
      set hsides : (activeSides lt S).Nonempty := activeSides_nonempty lt hS hne
      set hex := Finset.exists_max_image (activeSides lt S) (sideDeg lt S) hsides
      set e := Classical.choose hex
      set grp := sideSources lt S e
      have hspec_e := Classical.choose_spec hex
      have he_mem : e ∈ activeSides lt S := hspec_e.1
      have he_max : ∀ e' ∈ activeSides lt S, sideDeg lt S e' ≤ sideDeg lt S e := hspec_e.2
      have hlt : (S \ grp).card < n := hcard ▸ card_sdiff_sideSources_lt lt he_mem
      have hIH := ih (S \ grp).card hlt (S \ grp) (Finset.sdiff_subset.trans hS) rfl
      set rest := greedyGroupsAux lt (S \ grp) (Finset.sdiff_subset.trans hS)
      have hgrp_sub : grp ⊆ S := Finset.filter_subset _ _
      have hunion : groupUnion (⟨e, grp⟩ :: rest) = S := by
        rw [groupUnion_cons, hIH.union_eq]
        exact Finset.union_sdiff_of_subset hgrp_sub
      have hpw : (⟨e, grp⟩ :: rest).Pairwise (fun g₁ g₂ => Disjoint g₁.sources g₂.sources) := by
        rw [List.pairwise_cons]
        refine ⟨?_, hIH.pairwise_disjoint⟩
        intro g' hg'
        rw [Finset.disjoint_left]
        intro q hqg hqg'
        have hqr : q ∈ S \ grp := hIH.union_eq ▸ mem_groupUnion_iff.mpr ⟨g', hg', hqg'⟩
        exact (Finset.mem_sdiff.mp hqr).2 hqg
      have hne_grp : grp.Nonempty :=
        Finset.card_pos.mp (sideDeg_pos_of_mem_activeSides lt he_mem)
      have hne_each : ∀ g ∈ (⟨e, grp⟩ :: rest), g.sources.Nonempty := by
        intro g hg
        rw [List.mem_cons] at hg
        rcases hg with rfl | hgr
        · exact hne_grp
        · exact hIH.nonempty_each g hgr
      have hcmem : ∀ g ∈ (⟨e, grp⟩ :: rest), ∀ q ∈ g.sources, g.center ∈ singleSides lt q := by
        intro g hg q hqg
        rw [List.mem_cons] at hg
        rcases hg with rfl | hgr
        · exact (Finset.mem_filter.mp hqg).2
        · exact hIH.center_mem_each g hgr q hqg
      have hnodup : ((⟨e, grp⟩ :: rest).map PageGroup.center).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hIH.centers_nodup⟩
        intro he_rest
        obtain ⟨g', hg', hce⟩ := List.mem_map.mp he_rest
        obtain ⟨q, hqg'⟩ := hIH.nonempty_each g' hg'
        have hq_in_rest : q ∈ S \ grp := hIH.union_eq ▸ mem_groupUnion_iff.mpr ⟨g', hg', hqg'⟩
        have hce' : g'.center = e := hce
        have he_in_q : e ∈ singleSides lt q := hce' ▸ hIH.center_mem_each g' hg' q hqg'
        exact (Finset.mem_sdiff.mp hq_in_rest).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq_in_rest).1, he_in_q⟩)
      have hstep : ∀ (i : ℕ) (hi : i < (⟨e, grp⟩ :: rest).length),
          let rem := groupUnion ((⟨e, grp⟩ :: rest).drop i)
          let g := (⟨e, grp⟩ :: rest)[i]
          g.sources = sideSources lt rem g.center ∧
          ∀ e' : Sym2 V, sideDeg lt rem e' ≤ g.sources.card := by
        intro i hi
        cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          rw [List.drop_zero, hunion]
          refine ⟨rfl, fun e' => ?_⟩
          by_cases he' : e' ∈ activeSides lt S
          · exact he_max e' he'
          · rw [sideDeg_eq_zero_of_notMem_activeSides lt he']
            exact Nat.zero_le _
        | succ j =>
          dsimp only [List.getElem_cons_succ]
          rw [List.drop_succ_cons]
          exact hIH.step_spec j (Nat.lt_of_succ_lt_succ hi)
      exact ⟨hunion, hpw, hne_each, hcmem, hnodup, hstep⟩
    · simp only [hne, ↓reduceDIte]
      have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hS_emp
      exact ⟨rfl, List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim, List.nodup_nil,
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem greedyGroups_spec {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsGreedySpec lt (singleSources lt) (greedyGroups lt) :=
  greedyGroupsAux_spec lt (singleSources lt) Subset.rfl

/-- The set `Y` of distinct group centers chosen by greedy grouping. -/
noncomputable def groupCenters {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  ((greedyGroups lt).map PageGroup.center).toFinset

theorem card_groupCenters {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (groupCenters lt).card = (greedyGroups lt).length := by
  unfold groupCenters
  rw [List.toFinset_card_of_nodup (greedyGroups_spec lt).centers_nodup, List.length_map]

theorem greedyGroups_sum_card {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ((greedyGroups lt).map (fun g => g.sources.card)).sum = (singleSources lt).card := by
  rw [← card_groupUnion_of_pairwise (greedyGroups_spec lt).pairwise_disjoint,
    (greedyGroups_spec lt).union_eq]

/-- Singleton groups (`|g.sources| = 1`), count `lam`. -/
noncomputable def singletonGroups {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : List (PageGroup V) :=
  (greedyGroups lt).filter (fun g => decide (g.sources.card = 1))


/-- Size-3 groups (`|g.sources| = 3`), count `M3`. -/
noncomputable def size3Groups {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : List (PageGroup V) :=
  (greedyGroups lt).filter (fun g => decide (g.sources.card = 3))

/-- Size-2 or size-≥4 groups (`|g.sources| = 2 ∨ 4 ≤ |g.sources|`), count `M24`. -/
noncomputable def size24Groups {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : List (PageGroup V) :=
  (greedyGroups lt).filter (fun g => decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card))


/-- Single sources belonging to singleton groups (`Q_L`, size `lam`). -/
noncomputable def Q_L {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  groupUnion (singletonGroups lt)

theorem Q_L_subset_singleSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Q_L lt ⊆ singleSources lt := by
  intro q hq
  obtain ⟨g, hg, hqg⟩ := mem_groupUnion_iff.mp hq
  have hg' : g ∈ greedyGroups lt := (List.mem_filter.mp hg).1
  exact (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg', hqg⟩

theorem Q_L_subset_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Q_L lt ⊆ lt.Q :=
  (Q_L_subset_singleSources lt).trans (singleSources_subset_Q lt)


/-- Every single source belongs to a unique group index in `greedyGroups lt`. -/
theorem exists_unique_group_index {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hq : q ∈ singleSources lt) :
    ∃ i : ℕ, ∃ hi : i < (greedyGroups lt).length, q ∈ (greedyGroups lt)[i].sources ∧
      ∀ j (hj : j < (greedyGroups lt).length), q ∈ (greedyGroups lt)[j].sources → j = i := by
  have hspec := greedyGroups_spec lt
  have hmem : q ∈ groupUnion (greedyGroups lt) := hspec.union_eq.symm ▸ hq
  obtain ⟨g, hg, hqg⟩ := mem_groupUnion_iff.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  refine ⟨i, hi, hqg, fun j hj hqj => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj := List.pairwise_iff_getElem.mp hspec.pairwise_disjoint j i hj hi hlt
    exact Finset.disjoint_left.mp hdisj hqj hqg
  · have hdisj := List.pairwise_iff_getElem.mp hspec.pairwise_disjoint i j hi hj hgt
    exact Finset.disjoint_left.mp hdisj hqg hqj

/-- Formation-step degree bound: when group `i` of size `δ` is formed, every
blue side has remaining degree at most `δ`. -/
theorem greedyGroups_step_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {i : ℕ} (hi : i < (greedyGroups lt).length) (e' : Sym2 V) :
    sideDeg lt (groupUnion ((greedyGroups lt).drop i)) e' ≤ (greedyGroups lt)[i].sources.card :=
  ((greedyGroups_spec lt).step_spec i hi).2 e'


/-- The family `L` of unique free pages of singleton-group sources `Q_L`. -/
noncomputable def L_pages {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  (Q_L lt).image (singlePage lt)

/-- Singleton-group single sources have pairwise edge-disjoint unique free pages. -/
theorem Q_L_pages_pairwise_disjoint {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (Q_L lt : Set (Finset V)).Pairwise
      (fun q₁ q₂ => Disjoint (triEdges (singlePage lt q₁)) (triEdges (singlePage lt q₂))) := by
  intro q₁ h1 q₂ h2 hne
  have hq1s : q₁ ∈ singleSources lt := Q_L_subset_singleSources lt h1
  have hq2s : q₂ ∈ singleSources lt := Q_L_subset_singleSources lt h2
  have hq1Q : q₁ ∈ lt.Q := singleSources_subset_Q lt hq1s
  have hq2Q : q₂ ∈ lt.Q := singleSources_subset_Q lt hq2s
  -- Locate singleton groups containing q₁ and q₂
  obtain ⟨g₁, hg1_f, hq1_g1⟩ := mem_groupUnion_iff.mp h1
  obtain ⟨g₂, hg2_f, hq2_g2⟩ := mem_groupUnion_iff.mp h2
  have hg1_mem : g₁ ∈ greedyGroups lt := (List.mem_filter.mp hg1_f).1
  have hg1_card : g₁.sources.card = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hg1_f).2
  have hg2_mem : g₂ ∈ greedyGroups lt := (List.mem_filter.mp hg2_f).1
  have hg2_card : g₂.sources.card = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hg2_f).2
  obtain ⟨i₁, hi1, hg1_eq⟩ := List.getElem_of_mem hg1_mem
  obtain ⟨i₂, hi2, hg2_eq⟩ := List.getElem_of_mem hg2_mem
  have hq1_i1 : q₁ ∈ (greedyGroups lt)[i₁].sources := hg1_eq.symm ▸ hq1_g1
  have hq2_i2 : q₂ ∈ (greedyGroups lt)[i₂].sources := hg2_eq.symm ▸ hq2_g2
  let m := min i₁ i₂
  have hm_lt : m < (greedyGroups lt).length := min_lt_iff.mpr (Or.inl hi1)
  have hm_card1 : (greedyGroups lt)[m].sources.card = 1 := by
    by_cases hle : i₁ ≤ i₂
    · have : m = i₁ := min_eq_left hle
      simp only [this, hg1_eq, hg1_card]
    · have : m = i₂ := min_eq_right (le_of_not_ge hle)
      simp only [this, hg2_eq, hg2_card]
  have hmem_drop : ∀ (j : ℕ) (hj : j < (greedyGroups lt).length), m ≤ j →
      (greedyGroups lt)[j] ∈ (greedyGroups lt).drop m := by
    intro j hj hmj
    have hidx : j - m < ((greedyGroups lt).drop m).length := by simp; omega
    have hget : ((greedyGroups lt).drop m)[j - m]'hidx = (greedyGroups lt)[j] := by
      simp [Nat.add_sub_of_le hmj]
    rw [← hget]
    exact List.getElem_mem hidx
  have hq1_rem : q₁ ∈ groupUnion ((greedyGroups lt).drop m) :=
    mem_groupUnion_iff.mpr ⟨(greedyGroups lt)[i₁], hmem_drop i₁ hi1 (min_le_left _ _), hq1_i1⟩
  have hq2_rem : q₂ ∈ groupUnion ((greedyGroups lt).drop m) :=
    mem_groupUnion_iff.mpr ⟨(greedyGroups lt)[i₂], hmem_drop i₂ hi2 (min_le_right _ _), hq2_i2⟩
  -- Neither blue sides nor red bases can intersect
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [← singleSides_union_base hq1s, Finset.mem_union] at he1
  rw [← singleSides_union_base hq2s, Finset.mem_union] at he2
  rcases he1 with hs1 | hb1 <;> rcases he2 with hs2 | hb2
  · have hsub2 : ({q₁, q₂} : Finset (Finset V)) ⊆
        sideSources lt (groupUnion ((greedyGroups lt).drop m)) e := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hq1_rem, hs1⟩
      · exact Finset.mem_filter.mpr ⟨hq2_rem, hs2⟩
    have hle2 : 2 ≤ sideDeg lt (groupUnion ((greedyGroups lt).drop m)) e := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_pair hne] at this
    have hdeg := greedyGroups_step_degree lt hm_lt e
    omega
  · exact (Finset.mem_sdiff.mp hb2).2 (Finset.mem_sdiff.mp (singleSides_subset_freeBlue hq1s hs1)).1
  · exact (Finset.mem_sdiff.mp hb1).2 (Finset.mem_sdiff.mp (singleSides_subset_freeBlue hq2s hs2)).1
  · exact hne (owner_eq_of_mem_triEdges lt.Q_pack_G hq1Q hq2Q
      (sourceBaseSet_subset_triEdges lt.O q₁ hb1) (sourceBaseSet_subset_triEdges lt.O q₂ hb2))

/-- The singleton-group free pages `L` form a triangle packing in `lt.H`. -/
theorem L_pages_packing {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsTrianglePacking lt.H (L_pages lt) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hF
    exact (singlePage_isFreePage (Q_L_subset_singleSources lt hq)).2.1
  · intro F₁ h1 F₂ h2 hne
    obtain ⟨q₁, hq1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
    obtain ⟨q₂, hq2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
    exact Q_L_pages_pairwise_disjoint lt hq1 hq2 (fun hEq => hne (by rw [hEq]))

theorem card_L_pages {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (L_pages lt).card = (Q_L lt).card := by
  unfold L_pages
  apply Finset.card_image_of_injOn
  intro q₁ h1 q₂ h2 hEq
  exact (singlePage_isFreePage (Q_L_subset_singleSources lt h1)).source_unique
    (hEq ▸ singlePage_isFreePage (Q_L_subset_singleSources lt h2))


/-- Roots in `O` paired with some outer page in `A`. -/
def pairedRootsB (O A : Finset (Finset V)) : Finset (Finset V) :=
  O.filter (fun R => ¬ Disjoint (triEdges R) (packEdges A))

/-- Unpaired roots in `O \ pairedRootsB O A`. -/
def unpairedRootsB (O A : Finset (Finset V)) : Finset (Finset V) :=
  O \ pairedRootsB O A

/-- Private single sources in `Q_L` (size `b`). -/
noncomputable def Q_L_priv {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  (Q_L lt).filter (IsPrivateSource lt)

/-- Distinct hinges of private single sources in `Q_L` (`H_L`, size `j ≤ b`). -/
noncomputable def H_L {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (Q_L_priv lt).biUnion (hingeEdgeSet lt)

/-- Nonprivate sources in `Q_L` whose two wing triangles `{a, z, x}, {b, z, x}`
are neither unpaired roots in `O \ pairedRootsB O A` (size `lam_safe`). -/
noncomputable def Q_L_safe {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  (Q_L lt).filter (fun q =>
    ¬ IsPrivateSource lt q ∧ Disjoint (singleWingTris lt q) (unpairedRootsB lt.O lt.A))

/-- Remaining nonprivate sources in `Q_L` having at least one wing triangle in
`unpairedRootsB O A` (size `lam_root`). -/
noncomputable def Q_L_root {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  (Q_L lt).filter (fun q =>
    ¬ IsPrivateSource lt q ∧ ¬ Disjoint (singleWingTris lt q) (unpairedRootsB lt.O lt.A))

theorem Q_L_priv_subset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Q_L_priv lt ⊆ Q_L lt :=
  Finset.filter_subset _ _

theorem Q_L_safe_subset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Q_L_safe lt ⊆ Q_L lt :=
  Finset.filter_subset _ _


theorem card_H_L_le_card_Q_L_priv {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (H_L lt).card ≤ (Q_L_priv lt).card := by
  calc
    (H_L lt).card ≤ ∑ q ∈ Q_L_priv lt, (hingeEdgeSet lt q).card := Finset.card_biUnion_le
    _ = ∑ _q ∈ Q_L_priv lt, 1 := Finset.sum_congr rfl (fun q hq =>
      card_hingeEdgeSet (Q_L_subset_singleSources lt (Q_L_priv_subset lt hq)))
    _ = (Q_L_priv lt).card := by simp

theorem H_L_subset_edgeFinset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : H_L lt ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp he
  exact hingeEdgeSet_subset_edgeFinset_of_private (Finset.mem_filter.mp hq).2 heq

theorem disjoint_Q_L_priv_safe {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Disjoint (Q_L_priv lt) (Q_L_safe lt) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2

theorem disjoint_Q_L_priv_root {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Disjoint (Q_L_priv lt) (Q_L_root lt) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2

theorem disjoint_Q_L_safe_root {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Disjoint (Q_L_safe lt) (Q_L_root lt) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2

theorem Q_L_eq_partition {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    Q_L lt = Q_L_priv lt ∪ Q_L_safe lt ∪ Q_L_root lt := by
  ext q
  simp only [Q_L_priv, Q_L_safe, Q_L_root, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hq
    by_cases hp : IsPrivateSource lt q
    · exact Or.inl (Or.inl ⟨hq, hp⟩)
    · by_cases hd : Disjoint (singleWingTris lt q) (unpairedRootsB lt.O lt.A)
      · exact Or.inl (Or.inr ⟨hq, hp, hd⟩)
      · exact Or.inr ⟨hq, hp, hd⟩
  · rintro ((⟨hq, _⟩ | ⟨hq, _, _⟩) | ⟨hq, _, _⟩) <;> exact hq

theorem Q_L_card_eq_partition {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (Q_L lt).card = (Q_L_priv lt).card + (Q_L_safe lt).card + (Q_L_root lt).card := by
  have hd1 := disjoint_Q_L_priv_safe lt
  have hd2 : Disjoint (Q_L_priv lt ∪ Q_L_safe lt) (Q_L_root lt) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_Q_L_priv_root lt, disjoint_Q_L_safe_root lt⟩
  conv_lhs => rw [Q_L_eq_partition lt]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

theorem mem_Q_L_safe_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hapex : sourceApexSet lt.O q = {z})
    (hfree : freeApices lt q = {x}) :
    q ∈ Q_L_safe lt ↔
      q ∈ Q_L lt ∧ ¬ IsPrivateSource lt q ∧
      ({a, z, x} : Finset V) ∉ unpairedRootsB lt.O lt.A ∧
      ({b, z, x} : Finset V) ∉ unpairedRootsB lt.O lt.A := by
  simp only [Q_L_safe, Finset.mem_filter, singleWingTris_eq hverts hapex hfree,
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left]

end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


/-- Blue edges belonging to the packing `lt.P`. -/
def blueEdgesP {G : SimpleGraph V} (lt : LexTriple G) : Finset (Sym2 V) :=
  packEdges lt.P ∩ packEdges lt.O

/-- Selected red bases of all repeated sources (`B_h`). -/
def repeatedBases {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (repeatedSources lt).biUnion (sourceBaseSet lt.O)

/-- Explicit residual cover `E_res = E(A) ∪ E_blue(P) ∪ B_h ∪ Y`. -/
noncomputable def E_res {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  packEdges lt.A ∪ blueEdgesP lt ∪ repeatedBases lt ∪ groupCenters lt


theorem card_allSelectedBases {G : SimpleGraph V} (lt : LexTriple G) :
    (allSelectedBases lt).card = lt.Q.card := by
  unfold allSelectedBases
  have hpw : Set.PairwiseDisjoint (lt.Q : Set (Finset V)) (sourceBaseSet lt.O) :=
    fun q₁ h1 q₂ h2 hne =>
      (lt.Q_pack_G.2 h1 h2 hne).mono (sourceBaseSet_subset_triEdges _ _)
        (sourceBaseSet_subset_triEdges _ _)
  rw [Finset.card_biUnion hpw]
  have hsum : ∑ q ∈ lt.Q, (sourceBaseSet lt.O q).card = ∑ _q ∈ lt.Q, 1 :=
    Finset.sum_congr rfl (fun q hq => card_sourceBaseSet (mem_Q_iff.mp hq).2)
  rw [hsum]
  simp


theorem card_repeatedBases_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (repeatedBases lt).card ≤ (repeatedSources lt).card := by
  calc
    (repeatedBases lt).card ≤ ∑ q ∈ repeatedSources lt, (sourceBaseSet lt.O q).card :=
      Finset.card_biUnion_le
    _ = ∑ _q ∈ repeatedSources lt, 1 := Finset.sum_congr rfl (fun q hq =>
      card_sourceBaseSet (mem_Q_iff.mp (repeatedSources_subset_Q lt hq)).2)
    _ = (repeatedSources lt).card := by simp


/-- Candidate apex list `X_q^0 ⊆ freeApices lt q`: size 1 for `q ∈ Q_L` and
size 2 for `q ∈ repeatedSources lt`. -/
noncomputable def candApices {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset V :=
  if h : 2 ≤ (freeApices lt q).card then
    Classical.choose (Finset.exists_subset_card_eq h)
  else
    freeApices lt q

theorem candApices_subset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : candApices lt q ⊆ freeApices lt q := by
  unfold candApices
  by_cases h : 2 ≤ (freeApices lt q).card
  · simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  · simp only [h, ↓reduceDIte]
    exact Subset.rfl

theorem candApices_eq_of_mem_Q_L {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ Q_L lt) :
    candApices lt q = freeApices lt q ∧ (candApices lt q).card = 1 := by
  have h1 : (freeApices lt q).card = 1 := (Finset.mem_filter.mp (Q_L_subset_singleSources lt hq)).2
  have hnot2 : ¬ (2 ≤ (freeApices lt q).card) := by omega
  have heq : candApices lt q = freeApices lt q := by
    unfold candApices
    simp only [hnot2, ↓reduceDIte]
  exact ⟨heq, by rw [heq, h1]⟩

theorem card_candApices_of_mem_repeated {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ repeatedSources lt) :
    (candApices lt q).card = 2 := by
  have h2 : 2 ≤ (freeApices lt q).card := (Finset.mem_filter.mp hq).2
  unfold candApices
  simp only [h2, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq h2)).2

/-- `Delta_q = {s(z, x)} ∩ E(G)` for `q ∈ Q_L`. -/
def deltaEdges {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset (Sym2 V) :=
  hingeEdgeSet lt q ∩ G.edgeFinset

/-- Sources whose gates are initially omitted: `Q_L ∪ Q_>=2`. -/
noncomputable def omittedSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  Q_L lt ∪ repeatedSources lt

/-- Initially omitted blue gates `⋃_{q ∈ Q_L ∪ Q_>=2} gates(q)`. -/
noncomputable def omittedGates {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (omittedSources lt).biUnion (sourceGates lt.O)


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds


