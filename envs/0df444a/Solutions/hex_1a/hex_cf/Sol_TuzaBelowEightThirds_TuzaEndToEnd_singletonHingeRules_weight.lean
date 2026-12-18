-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.singletonHingeRules_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.369271+00:00
-- url     : https://prove2.me/submissions/da39c92c-bc2b-4682-a1ce-ac6ac907a399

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_fd.hex_0b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_noncross_edge
import Theorems.hex_83.hex_22.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_private_hinge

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


 theorem privHingeRule_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hpriv : IsPrivateSource lt q) :
    8 * ruleCount (privHingeRule lt hpriv) = 3 * 2 ^ Fintype.card V := by
  unfold privHingeRule
  set h := one_gate_private_exists (Classical.choose_spec hpriv.2).1 (Classical.choose_spec hpriv.2).2
  set a := Classical.choose h.2
  set b := Classical.choose (Classical.choose_spec h.2)
  set z := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
  set x := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
  exact ruleCount_private_hinge s(z, x) hsp.2.2.2.2.2.1 hsp.2.1.symm hsp.2.2.1.symm
    hsp.2.2.2.1.symm hsp.2.2.2.2.1.symm hsp.1


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    8 * ((singletonHingeRules lt).map ruleCount).sum ≤
      ((Q_L_priv lt).card + 2 * (H_L lt).card) * 2 ^ Fintype.card V := by
  have hper : ∀ e : { e : Sym2 V // e ∈ H_L lt },
      8 * ruleCount (singletonHingeRuleFor lt e) ≤
        ((privFilter lt e.1).card + 2) * 2 ^ Fintype.card V := by
    intro e
    unfold singletonHingeRuleFor
    by_cases h1 : (privFilter lt e.1).card = 1
    · rw [dif_pos h1, privHingeRule_weight lt, h1]
    · rw [dif_neg h1]
      have hpos : 1 ≤ (privFilter lt e.1).card := by
        obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp e.2
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, heq⟩⟩
      have hnd : ¬ e.1.IsDiag := not_isDiag_of_mem_edgeFinset (H_L_subset_edgeFinset lt e.2)
      rw [ruleCount_noncross_edge hnd]
      exact Nat.mul_le_mul_right _ (by omega)
  have hsum_list : ∀ L : List { e : Sym2 V // e ∈ H_L lt },
      8 * ((L.map (singletonHingeRuleFor lt)).map ruleCount).sum ≤
        (L.map (fun e => (privFilter lt e.1).card + 2)).sum * 2 ^ Fintype.card V := by
    intro L
    induction L with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add (hper e) ih
  have hsum_eq :
      ((H_L lt).attach.toList.map (fun e => (privFilter lt e.1).card + 2)).sum =
        ∑ e ∈ H_L lt, ((privFilter lt e).card + 2) := by
    have h1 : ((H_L lt).attach.toList.map (fun e => (privFilter lt e.1).card + 2)).sum =
        ∑ e ∈ (H_L lt).attach, ((privFilter lt e.1).card + 2) := by
      simp only [Finset.sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [h1]
    exact Finset.sum_attach (H_L lt) (fun e => (privFilter lt e).card + 2)
  have hpart : ∑ e ∈ H_L lt, (privFilter lt e).card = (Q_L_priv lt).card := by
    have hdisj : Set.PairwiseDisjoint (H_L lt : Set (Sym2 V)) (privFilter lt) := by
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      have hq1' := Finset.mem_filter.mp hq1
      have hq2' := Finset.mem_filter.mp hq2
      have hcard1 := card_hingeEdgeSet (Q_L_subset_singleSources lt (Q_L_priv_subset lt hq1'.1))
      obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
      have hm1 := hq1'.2; have hm2 := hq2'.2
      rw [he0, Finset.mem_singleton] at hm1 hm2
      exact hne (hm1.trans hm2.symm)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext q
    simp only [privFilter, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hq, _⟩; exact hq
    · intro hq
      have hcard1 := card_hingeEdgeSet (Q_L_subset_singleSources lt (Q_L_priv_subset lt hq))
      obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
      have he0_mem : e0 ∈ hingeEdgeSet lt q := by rw [he0]; simp
      exact ⟨e0, Finset.mem_biUnion.mpr ⟨q, hq, he0_mem⟩, hq, he0_mem⟩
  calc
    8 * ((singletonHingeRules lt).map ruleCount).sum
        ≤ ((H_L lt).attach.toList.map (fun e => (privFilter lt e.1).card + 2)).sum * 2 ^ Fintype.card V :=
      hsum_list _
    _ = (∑ e ∈ H_L lt, ((privFilter lt e).card + 2)) * 2 ^ Fintype.card V := by rw [hsum_eq]
    _ = ((Q_L_priv lt).card + 2 * (H_L lt).card) * 2 ^ Fintype.card V := by
      rw [Finset.sum_add_distrib, hpart, Finset.sum_const, smul_eq_mul]; ring
