-- Prove2me | Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
-- name    : TuzaBelowEightThirds_TuzaSection34_part2
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:48:58.961299+00:00
-- url     : https://prove2.me/theorems/37efa631-b0f4-5f57-9351-59e022d452e1
-- title:
--   Group-Level Check-Triangle Rule Families, Cross-Covered Gates, and Set-Aside Cap Helpers (Part 2/2)
-- statement:
--   Second half of the Section 3-4 definitions assembling the full check-triangle rule system and position-level set-aside cap machinery for a lexicographically optimal three-packing $(O, A, P)$.
--
--   - **Selected-page noncentral and private rules (`ncOrPrivRuleFor`):** assigns to each selected source $q$ in a nonsingleton greedy group of size $\delta$ its weight-$3$ private hinge rule if $q$ is private, the weight-$4$ unconditional crossing rule on its noncentral gate if $q$ is nonprivate and $\delta \ge 4$, or the conditional gate-partners rule against its remaining noncentral partners if $q$ is nonprivate and $\delta \in \{2, 3\}$.
--   - **Central contact rule families (`centralRuleFor`, `centralAdjB`, `threeCoverBits`, `fourCoverBits`, `triangleFree_3`, `triangleFree_4`, `centralPartners`, `centralGroupRules2`, `centralGroupRules3`, `centralGroupRules4`, `centralGroupRules`):** converts central adjacency into triangle-free $3$- and $4$-vertex graphs, extracts bounded-cost vertex-cover indicators from the finite triangle-free cover theorems, and builds the central contact rule list on the $\min(\delta, 4)$ selected pages of each nonsingleton group.
--   - **Complete check rules and credited crossing gates (`groupRules`, `checkRules`, `crossCoveredGates`):** combines unselected crossing rules, selected noncentral/private rules, and central contact rules into `groupRules`, unions these with `singletonHingeRules` to form `checkRules`, and defines `crossCoveredGates` as the exact set of gates receiving unconditional crossing rules (both gates of unselected pages in $\delta > 4$ groups and noncentral gates of selected nonprivate pages in $\delta \ge 4$ groups).
--   - **Arithmetic helper (`min_sum_le_sum_min_two`):** establishes subadditivity of $x \mapsto \min(x, 2)$ over finite sums for distributing the position-level weight-$4$ cap across greedy groups.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 3-4 (TuzaSection34.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Std
import Definitions.hex_19.hex_76.Def_TuzaBelowEightThirds_Contacts
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


/-- Noncentral or private rule for one selected page `q` in a nonsingleton group `idx`:
- if `q` is private: weight-3 private hinge rule;
- else if `4 ≤ δ`: unconditional weight-4 crossing rule on its noncentral gate;
- else (`δ ∈ {2, 3}`): weight `≤ δ` gate-partners rule on its noncentral gate. -/
 noncomputable def ncOrPrivRuleFor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length)
    (q : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] }) : ColorRule V :=
  let g := (greedyGroups lt)[idx.1]
  have hqg : q.1 ∈ g.sources := selectedSet_subset g q.2
  have hqs : q.1 ∈ singleSources lt :=
    (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, List.getElem_mem idx.2, hqg⟩
  have hc : g.center ∈ singleSides lt q.1 :=
    (greedyGroups_spec lt).center_mem_each g (List.getElem_mem idx.2) q.1 hqg
  have hcards := central_noncentral_cards hqs hc
  if hpriv : IsPrivateSource lt q.1 then
    privHingeRule lt hpriv
  else if 4 ≤ g.sources.card then
    crossGateRule (uniqElem hcards.2.2.2.1)
  else
    gatePartnersRule (uniqElem hcards.2.1) (uniqElem hcards.2.2.2.2.2)
      (noncentralPartnerHeads lt idx q.1 hqg)


/-- Central gate-partners rule for a selected source `q ∈ g.sources` against a subset
`partners ⊆ g.sources` of central-adjacent partners. -/
 noncomputable def centralRuleFor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    {q : Finset V} (hq : q ∈ g.sources) (partners : Finset (Finset V)) : ColorRule V :=
  have hqs : q ∈ singleSources lt :=
    (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq⟩
  have hc : g.center ∈ singleSides lt q :=
    (greedyGroups_spec lt).center_mem_each g hg q hq
  have hcards := central_noncentral_cards hqs hc
  gatePartnersRule (uniqElem hcards.1) (uniqElem hcards.2.2.2.2.2)
    (partners.biUnion (sourceApexSet lt.O))


/-- Canonical boolean indicator for `CentralAdj` (single `Classical.propDecidable` instance). -/
 noncomputable def centralAdjB [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (g : PageGroup V) (q₁ q₂ : Finset V) : Bool :=
  @decide (CentralAdj lt g q₁ q₂) (Classical.propDecidable _)

 theorem centralAdjB_eq_true [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} {q₁ q₂ : Finset V} :
    centralAdjB lt g q₁ q₂ = true ↔ CentralAdj lt g q₁ q₂ := by
  unfold centralAdjB
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

 theorem centralAdjB_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} {q₁ q₂ : Finset V} :
    centralAdjB lt g q₁ q₂ = centralAdjB lt g q₂ q₁ := by
  unfold centralAdjB
  exact (@decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _)).mpr
    ⟨centralAdj_symm, centralAdj_symm⟩


/-- Pure Bool-level cover bit extractor for `TuzaContacts.three_gate_cover`. -/
 noncomputable def threeCoverBits (ab ac bc : Bool)
    (htf : TuzaContacts.triangleFree ⟨ab, ac, false, bc, false, false⟩ = true) :
    Bool × Bool × Bool :=
  let h := TuzaContacts.three_gate_cover ab ac bc htf
  (Classical.choose h,
   Classical.choose (Classical.choose_spec h),
   Classical.choose (Classical.choose_spec (Classical.choose_spec h)))


/-- Pure Bool-level cover bit extractor for `TuzaContacts.four_gate_cover`. -/
 noncomputable def fourCoverBits (cg : TuzaContacts.Graph)
    (htf : TuzaContacts.triangleFree cg = true) :
    Bool × Bool × Bool × Bool :=
  let h := TuzaContacts.four_gate_cover cg htf
  (Classical.choose h,
   Classical.choose (Classical.choose_spec h),
   Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
   Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))


 theorem triangleFree_3 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} (hg : g ∈ greedyGroups lt) (q0 q1 q2 : Finset V) :
    TuzaContacts.triangleFree ⟨centralAdjB lt g q0 q1, centralAdjB lt g q0 q2, false,
      centralAdjB lt g q1 q2, false, false⟩ = true := by
  simp only [TuzaContacts.triangleFree, Bool.and_false, Bool.not_false, Bool.and_true,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  by_contra h
  push Not at h
  exact centralAdj_triangleFree hg
    (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.1.1))
    (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.1.2))
    (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.2))

 theorem triangleFree_4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} (hg : g ∈ greedyGroups lt) (q0 q1 q2 q3 : Finset V) :
    TuzaContacts.triangleFree ⟨centralAdjB lt g q0 q1, centralAdjB lt g q0 q2,
      centralAdjB lt g q0 q3, centralAdjB lt g q1 q2,
      centralAdjB lt g q1 q3, centralAdjB lt g q2 q3⟩ = true := by
  simp only [TuzaContacts.triangleFree, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
    (by_contra h; push Not at h; exact centralAdj_triangleFree hg
      (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.1.1))
      (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.1.2))
      (centralAdjB_eq_true.mp (Bool.eq_true_of_not_eq_false h.2)))

 noncomputable def centralPartners [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (g : PageGroup V) (q : Finset V) (S : Finset (Finset V)) :
    Finset (Finset V) :=
  S.filter (fun q' => centralAdjB lt g q q' = true)

 theorem mem_centralPartners_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} {q q' : Finset V} {S : Finset (Finset V)} :
    q' ∈ centralPartners lt g q S ↔ q' ∈ S ∧ CentralAdj lt g q q' := by
  simp [centralPartners, centralAdjB_eq_true]


 theorem bool_cond_rule_weight [Fintype V]
    (b : Bool) (r : ColorRule V) (w : ℕ)
    (hr : 8 * ruleCount r ≤ w * 2 ^ Fintype.card V) :
    8 * ((if b = true then [r] else []).map ruleCount).sum ≤ (b.toNat * w) * 2 ^ Fintype.card V := by
  cases b
  · simp
  · simpa using hr

/-- Central rules for 2 selected pages. -/
 noncomputable def centralGroupRules2 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 : Finset V) (hq0 : q0 ∈ g.sources) : List (ColorRule V) :=
  if centralAdjB lt g q0 q1 = true then [centralRuleFor lt hg hq0 {q1}] else []

/-- Central rules for 3 selected pages via `TuzaContacts.three_gate_cover`. -/
 noncomputable def centralGroupRules3 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 q2 : Finset V) (hq0 : q0 ∈ g.sources) (hq1 : q1 ∈ g.sources) (hq2 : q2 ∈ g.sources) :
    List (ColorRule V) :=
  let t := threeCoverBits (centralAdjB lt g q0 q1) (centralAdjB lt g q0 q2)
    (centralAdjB lt g q1 q2) (triangleFree_3 hg q0 q1 q2)
  (if t.1 = true then [centralRuleFor lt hg hq0 (centralPartners lt g q0 {q1, q2})] else []) ++
  (if t.2.1 = true then [centralRuleFor lt hg hq1 (centralPartners lt g q1 {q0, q2})] else []) ++
  (if t.2.2 = true then [centralRuleFor lt hg hq2 (centralPartners lt g q2 {q0, q1})] else [])

/-- Central rules for 4 selected pages via `TuzaContacts.four_gate_cover`. -/
 noncomputable def centralGroupRules4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 q2 q3 : Finset V)
    (hq0 : q0 ∈ g.sources) (hq1 : q1 ∈ g.sources)
    (hq2 : q2 ∈ g.sources) (hq3 : q3 ∈ g.sources) : List (ColorRule V) :=
  let cg : TuzaContacts.Graph :=
    ⟨centralAdjB lt g q0 q1, centralAdjB lt g q0 q2, centralAdjB lt g q0 q3,
     centralAdjB lt g q1 q2, centralAdjB lt g q1 q3, centralAdjB lt g q2 q3⟩
  let t := fourCoverBits cg (triangleFree_4 hg q0 q1 q2 q3)
  (if t.1 = true then [centralRuleFor lt hg hq0 (centralPartners lt g q0 {q1, q2, q3})] else []) ++
  (if t.2.1 = true then [centralRuleFor lt hg hq1 (centralPartners lt g q1 {q0, q2, q3})] else []) ++
  (if t.2.2.1 = true then [centralRuleFor lt hg hq2 (centralPartners lt g q2 {q0, q1, q3})] else []) ++
  (if t.2.2.2 = true then [centralRuleFor lt hg hq3 (centralPartners lt g q3 {q0, q1, q2})] else [])


/-- Central contact rules for `selectedList g` (length 2, 3, or 4) of a nonsingleton group `g`. -/
 noncomputable def centralGroupRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt) : List (ColorRule V) :=
  if h2 : (selectedList g).length = 2 then
    centralGroupRules2 lt hg ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
  else if h3 : (selectedList g).length = 3 then
    centralGroupRules3 lt hg
      ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega)) ((selectedList g)[2]'(by omega))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
  else if h4 : (selectedList g).length = 4 then
    centralGroupRules4 lt hg
      ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega))
      ((selectedList g)[2]'(by omega)) ((selectedList g)[3]'(by omega))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
      (selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _))
  else
    []


/-- Helper lifting a single-rule hit into any rule list containing that rule. -/
 theorem lift_single_rule_hit {J : Finset V} {c : V → Bool}
    {r : ColorRule V} {L : List (ColorRule V)} (hrL : r ∈ L)
    (hhit : ¬ Disjoint (triEdges J) (firedEdges [r] c)) :
    ¬ Disjoint (triEdges J) (firedEdges L c) := by
  rw [Finset.not_disjoint_iff] at hhit ⊢
  obtain ⟨ed, hedJ, hedF⟩ := hhit
  obtain ⟨r', hr', hrf, rfl⟩ := mem_firedEdges_iff.mp hedF
  rw [List.mem_singleton] at hr'
  rw [hr'] at hedJ hrf
  exact ⟨r.edge, hedJ, mem_firedEdges_iff.mpr ⟨r, hrL, hrf, rfl⟩⟩


/-- Full rule list for group `idx`: empty for singleton groups; unselected + noncentral/private
+ central rules for nonsingleton groups. -/
noncomputable def groupRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) : List (ColorRule V) :=
  let g := (greedyGroups lt)[idx.1]
  if g.sources.card = 1 then
    []
  else
    ((unselectedSet g).toList.map (bothGatesCrossRules lt)).flatten ++
    (selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx) ++
    centralGroupRules lt (List.getElem_mem idx.2)

/-- Complete check-triangle rule list covering every check triangle in `H` plus
unconditional crossing rules on unselected pages (`δ > 4`) and selected nonprivate
noncentral gates (`δ ≥ 4`). -/
noncomputable def checkRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : List (ColorRule V) :=
  singletonHingeRules lt ++
  ((List.finRange (greedyGroups lt).length).map (groupRules lt)).flatten

/-- Gates receiving an unconditional crossing rule (`crossGateRule`) in `checkRules lt`:
both gates of every unselected page in a `δ > 4` group, and the noncentral gate of
every selected nonprivate page in a `δ ≥ 4` group. -/
noncomputable def crossCoveredGates [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  by
    classical
    exact ((greedyGroups lt).filter (fun g => decide (4 ≤ g.sources.card))).toFinset.biUnion
      (fun g =>
        (unselectedSet g).biUnion (sourceGates lt.O) ∪
        ((selectedSet g).filter (fun q => ¬ IsPrivateSource lt q)).biUnion
          (noncentralGateSet lt g.center))


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]

 theorem min_sum_le_sum_min_two {α : Type*} (S : Finset α) (f : α → ℕ) :
    min (∑ x ∈ S, f x) 2 ≤ ∑ x ∈ S, min (f x) 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [Nat.min_def] at ih ⊢
    split_ifs at ih ⊢ <;> omega


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds


