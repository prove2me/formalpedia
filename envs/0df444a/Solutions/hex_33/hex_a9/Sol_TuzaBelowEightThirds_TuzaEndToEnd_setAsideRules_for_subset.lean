-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.setAsideRules_for_subset
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.178483+00:00
-- url     : https://prove2.me/submissions/9e1434d2-a39d-44f6-bc79-5c4a5227f9ed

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_fd.hex_0b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_noncross_edge
import Theorems.hex_95.hex_a1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_cross_edge
import Theorems.hex_43.hex_67.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_two_incident_cross

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


/-- If a boundary triangle `T` avoids `firedEdges initRules c`, then its outer
gate `g` and blue edge `e` both cross `c`, and its outside-`E_init` red edge
`rho` is noncrossing. -/
theorem boundary_uncovered_parities [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V}
    (hT : IsBoundaryTri G O A P T) {g e rho : Sym2 V}
    (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges A \ packEdges O)
    (he : ∃ R_u ∈ unpairedRoots O A, e ∈ triEdges R_u)
    (hrho : rho ∉ E_init G O A (Q O P))
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G O A (Q O P)) c)) :
    isCross c g = true ∧ isCross c e = true ∧ isCross c rho = false := by
  obtain ⟨R_u, hRu, heRu⟩ := he
  have hgEinit : g ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg).1))
  have heEinit : e ∈ E_init G O A (Q O P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_packEdges_iff.mpr ⟨R_u, unpairedRoots_subset O A hRu, heRu⟩)))
  have hcg : isCross c g = true := by
    cases h : isCross c g
    · exfalso
      have hgT : g ∈ triEdges T := by rw [hET]; simp
      apply Finset.disjoint_left.mp huncov hgT
      refine mem_firedEdges_iff.mpr ⟨⟨g, fun c => !isCross c g⟩, ?_, by simp [h], rfl⟩
      rw [initRules, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hgEinit, rfl⟩)
    · rfl
  have hce : isCross c e = true := by
    cases h : isCross c e
    · exfalso
      have heT : e ∈ triEdges T := by rw [hET]; simp
      apply Finset.disjoint_left.mp huncov heT
      refine mem_firedEdges_iff.mpr ⟨⟨e, fun c => !isCross c e⟩, ?_, by simp [h], rfl⟩
      rw [initRules, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heEinit, rfl⟩)
    · rfl
  have hcr : isCross c rho = false := by
    obtain ⟨x, hxT, hnc⟩ := exists_noncross_edge_of_tri hT.1.card_eq c
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · rw [hcg] at hnc; exact (Bool.false_ne_true hnc.symm).elim
    · rw [hce] at hnc; exact (Bool.false_ne_true hnc.symm).elim
    · exact hnc
  have _ := hrho
  exact ⟨hcg, hce, hcr⟩


theorem boundaryGroupRule_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A) :
    8 * ruleCount (boundaryGroupRule lt hR) = 4 * 2 ^ Fintype.card V := by
  have hspec := Classical.choose_spec (boundary_group_common_edge lt hR)
  unfold boundaryGroupRule
  dsimp only
  by_cases hmem : Classical.choose (boundary_group_common_edge lt hR) ∈
      E_init G lt.O lt.A (Q lt.O lt.P)
  · simp only [hmem, ↓reduceIte]
    exact ruleCount_cross_edge hspec.1
  · simp only [hmem, ↓reduceIte]
    exact ruleCount_noncross_edge hspec.1

theorem boundaryGroupRule_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R : Finset V} (hR : R ∈ pairedRoots lt.O lt.A)
    {T : Finset V} (hT : T ∈ boundaryGroup G lt.O lt.A lt.P R)
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges T) (firedEdges [boundaryGroupRule lt hR] c) := by
  have hspec := Classical.choose_spec (boundary_group_common_edge lt hR)
  set c_R := Classical.choose (boundary_group_common_edge lt hR) with hc_R_def
  have hcT : c_R ∈ triEdges T := hspec.2 T hT
  have hTb : IsBoundaryTri G lt.O lt.A lt.P T := (mem_boundaryGroup_iff.mp hT).1
  obtain ⟨g, e, rho, hET, _, _, _, hg, he, _, hrho, _, _, hgEinit, heEinit, _, _⟩ := hTb.edges_props
  have ⟨hcg, hce, hcr⟩ := boundary_uncovered_parities hTb hET hg he hrho huncov
  intro hdisj
  apply Finset.disjoint_left.mp hdisj hcT
  refine mem_firedEdges_iff.mpr ⟨boundaryGroupRule lt hR, List.mem_singleton_self _, ?_, rfl⟩
  unfold boundaryGroupRule
  dsimp only
  rw [← hc_R_def]
  rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hcT
  by_cases hmem : c_R ∈ E_init G lt.O lt.A (Q lt.O lt.P)
  · simp only [hmem, ↓reduceIte]
    rcases hcT with rfl | rfl | rfl
    · exact hcg
    · exact hce
    · exact (hrho hmem).elim
  · simp only [hmem, ↓reduceIte]
    rcases hcT with rfl | rfl | rfl
    · exact (hmem hgEinit).elim
    · exact (hmem heEinit).elim
    · simp [hcr]

end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


/-- Geometry helper: if `triEdges T = {g, e, rho}` with `g, e, rho` pairwise
distinct and `T.card = 3`, then `g` and `e` share a vertex `w` with `g = s(w, a)`,
`e = s(w, b)`, and `rho = s(a, b)` for pairwise distinct `w, a, b`. -/
theorem tri_two_edges_share_vertex {T : Finset V} (hT : T.card = 3)
    {g e rho : Sym2 V} (hET : triEdges T = {g, e, rho})
    (hge : g ≠ e) (hgr : g ≠ rho) (her : e ≠ rho) :
    ∃ w a b : V, w ≠ a ∧ w ≠ b ∧ a ≠ b ∧ g = s(w, a) ∧ e = s(w, b) ∧ rho = s(a, b) := by
  obtain ⟨u, v, z, huv, huz, hvz, _, hE3⟩ := tri_destruct hT
  have h12 : s(u, v) ≠ s(u, z) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvz h2
    · exact huz h1
  have h13 : s(u, v) ≠ s(v, z) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huz h1
  have h23 : s(u, z) ≠ s(v, z) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv h1
    · exact hvz h2.symm
  have hg3 : g ∈ ({s(u, v), s(u, z), s(v, z)} : Finset (Sym2 V)) := by
    rw [← hE3, hET]; simp
  have he3 : e ∈ ({s(u, v), s(u, z), s(v, z)} : Finset (Sym2 V)) := by
    rw [← hE3, hET]; simp
  have hrho3 : rho ∈ ({s(u, v), s(u, z), s(v, z)} : Finset (Sym2 V)) := by
    rw [← hE3, hET]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg3 he3 hrho3
  rcases hg3 with rfl | rfl | rfl <;> rcases he3 with rfl | rfl | rfl <;>
    rcases hrho3 with rfl | rfl | rfl
  all_goals first
    | exact (hge rfl).elim
    | exact (hgr rfl).elim
    | exact (her rfl).elim
    | exact ⟨u, v, z, huv, huz, hvz, rfl, rfl, rfl⟩
    | exact ⟨v, u, z, huv.symm, hvz, huz, Sym2.eq_swap, rfl, rfl⟩
    | exact ⟨u, z, v, huz, huv, hvz.symm, rfl, rfl, Sym2.eq_swap⟩
    | exact ⟨z, u, v, huz.symm, hvz.symm, huv, Sym2.eq_swap, Sym2.eq_swap, rfl⟩
    | exact ⟨v, z, u, hvz, huv.symm, huz.symm, rfl, Sym2.eq_swap, Sym2.eq_swap⟩
    | exact ⟨z, v, u, hvz.symm, huz.symm, huv.symm, Sym2.eq_swap, Sym2.eq_swap, Sym2.eq_swap⟩


theorem singleBoundaryRule_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V} (hT : IsBoundaryTri G O A P T) :
    8 * ruleCount (singleBoundaryRule hT) = 2 * 2 ^ Fintype.card V := by
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT.edges_props))
  obtain ⟨w, a, b, hwa, hwb, hab, hg_eq, he_eq, _⟩ :=
    tri_two_edges_share_vertex hT.1.card_eq hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1
  have hfn : (singleBoundaryRule hT).fires = fun c => isCross c s(w, a) && isCross c s(w, b) := by
    funext c
    exact congrArg₂ (fun x y => isCross c x && isCross c y) hg_eq he_eq
  show 8 * ruleCount ⟨(singleBoundaryRule hT).edge, (singleBoundaryRule hT).fires⟩ = _
  rw [hfn]
  exact ruleCount_two_incident_cross _ hwa hwb hab

theorem singleBoundaryRule_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A P : Finset (Finset V)} {T : Finset V} (hT : IsBoundaryTri G O A P T)
    {c : V → Bool}
    (huncov : Disjoint (triEdges T) (firedEdges (initRules G O A (Q O P)) c)) :
    ¬ Disjoint (triEdges T) (firedEdges [singleBoundaryRule hT] c) := by
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT.edges_props))
  have ⟨hcg, hce, _⟩ := boundary_uncovered_parities hT hsp.1 hsp.2.2.2.2.1
    hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 huncov
  intro hdisj
  have hrhoT : (singleBoundaryRule hT).edge ∈ triEdges T :=
    Eq.mp (congrArg (fun S => (singleBoundaryRule hT).edge ∈ S) hsp.1.symm)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  apply Finset.disjoint_left.mp hdisj hrhoT
  refine mem_firedEdges_iff.mpr ⟨singleBoundaryRule hT, List.mem_singleton_self _, ?_, rfl⟩
  exact congrArg₂ (· && ·) hcg hce


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS : ∀ T ∈ S_rem, IsBoundaryTri G lt.O lt.A lt.P T ∧
      posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    ∃ rules : List (ColorRule V),
      8 * (rules.map ruleCount).sum ≤
        (2 * ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
          min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2) *
        2 ^ Fintype.card V ∧
      (∀ T ∈ S_rem, ∀ c : V → Bool,
        Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c) →
        ¬ Disjoint (triEdges T) (firedEdges rules c)) := by
  classical
  let UT := untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)
  let Sat : Finset V → Finset (Finset V) := fun R' =>
    S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')
  let rulesAt : { R' : Finset V // R' ∈ UT } → List (ColorRule V) := fun R' =>
    if (Sat R'.1).card ≤ 2 then
      (Sat R'.1).attach.toList.map (fun T =>
        singleBoundaryRule (hS T.1 (Finset.mem_filter.mp T.2).1).1)
    else
      [boundaryGroupRule lt (untouchedPairedRoots_subset _ _ _ R'.2)]
  let rules : List (ColorRule V) := (UT.attach.toList.map rulesAt).flatten
  -- Weight of rulesAt R' is exact: 2 * min (Sat R').card 2 * 2^|V|.
  have hwt_at : ∀ R' : { R' : Finset V // R' ∈ UT },
      8 * ((rulesAt R').map ruleCount).sum =
        (2 * min (Sat R'.1).card 2) * 2 ^ Fintype.card V := by
    intro R'
    unfold rulesAt
    by_cases hle : (Sat R'.1).card ≤ 2
    · simp only [hle, ↓reduceIte, min_eq_left hle]
      have hsum2 : ∀ L : List (ColorRule V),
          (∀ r ∈ L, 8 * ruleCount r = 2 * 2 ^ Fintype.card V) →
          8 * (L.map ruleCount).sum = 2 * L.length * 2 ^ Fintype.card V := by
        intro L hL
        induction L with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
          rw [hL r (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem r hx))]
          ring
      rw [hsum2]
      · rw [List.length_map, Finset.length_toList, Finset.card_attach]
      · intro r hr
        obtain ⟨T, _, rfl⟩ := List.mem_map.mp hr
        exact singleBoundaryRule_weight _
    · have hge : 2 ≤ (Sat R'.1).card := by omega
      simp only [hle, ↓reduceIte, min_eq_right hge, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [boundaryGroupRule_weight lt (untouchedPairedRoots_subset _ _ _ R'.2)]
  -- Sum weights across UT.attach.toList.
  have hflat_wt : ∀ L : List { R' : Finset V // R' ∈ UT },
      8 * (((L.map rulesAt).flatten).map ruleCount).sum =
        (2 * (L.map (fun R' => min (Sat R'.1).card 2)).sum) * 2 ^ Fintype.card V := by
    intro L
    induction L with
    | nil => simp
    | cons R' Rs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.sum_cons, Nat.mul_add]
      rw [hwt_at R', ih]
      ring
  have hsum_eq :
      (UT.attach.toList.map (fun R' => min (Sat R'.1).card 2)).sum =
        ∑ R' ∈ UT, min (Sat R').card 2 := by
    have h1 : (UT.attach.toList.map (fun R' => min (Sat R'.1).card 2)).sum =
        ∑ R' ∈ UT.attach, min (Sat R'.1).card 2 := by
      simp only [Finset.sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [h1]
    exact Finset.sum_attach UT (fun R' => min (Sat R').card 2)
  refine ⟨rules, ?_, ?_⟩
  · change 8 * (((UT.attach.toList.map rulesAt).flatten).map ruleCount).sum ≤ _
    rw [hflat_wt, hsum_eq]
  · intro T hTS c huncov
    let R' := posOfBoundary lt.O lt.A T
    have hR'UT : R' ∈ UT := (hS T hTS).2
    have hTSat : T ∈ Sat R' := Finset.mem_filter.mpr ⟨hTS, rfl⟩
    have hhit_at : ¬ Disjoint (triEdges T) (firedEdges (rulesAt ⟨R', hR'UT⟩) c) := by
      unfold rulesAt
      by_cases hle : (Sat R').card ≤ 2
      · simp only [hle, ↓reduceIte]
        have h1 := singleBoundaryRule_covers (hS T hTS).1 huncov
        rw [Finset.not_disjoint_iff] at h1 ⊢
        obtain ⟨e, heT, heF⟩ := h1
        obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp heF
        rw [List.mem_singleton] at hr
        rw [hr] at heT hrf
        refine ⟨(singleBoundaryRule (hS T hTS).1).edge, heT,
          mem_firedEdges_iff.mpr ⟨singleBoundaryRule (hS T hTS).1, ?_, hrf, rfl⟩⟩
        exact List.mem_map.mpr ⟨⟨T, hTSat⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨T, hTSat⟩), rfl⟩
      · simp only [hle, ↓reduceIte]
        have hTg : T ∈ boundaryGroup G lt.O lt.A lt.P R' :=
          mem_boundaryGroup_iff.mpr ⟨(hS T hTS).1, rfl⟩
        exact boundaryGroupRule_covers lt (untouchedPairedRoots_subset _ _ _ hR'UT) hTg huncov
    rw [Finset.not_disjoint_iff] at hhit_at ⊢
    obtain ⟨e, heT, heF⟩ := hhit_at
    obtain ⟨r, hr, hrf, rfl⟩ := mem_firedEdges_iff.mp heF
    refine ⟨r.edge, heT, mem_firedEdges_iff.mpr ⟨r, ?_, hrf, rfl⟩⟩
    exact List.mem_flatten.mpr ⟨rulesAt ⟨R', hR'UT⟩,
      List.mem_map.mpr ⟨⟨R', hR'UT⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨R', hR'UT⟩), rfl⟩,
      hr⟩
