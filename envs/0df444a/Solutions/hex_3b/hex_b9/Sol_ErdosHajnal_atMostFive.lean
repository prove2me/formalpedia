-- Prove2me | solution 1 for ErdosHajnal.atMostFive
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-04T21:27:48.935853+00:00
-- url     : https://prove2.me/submissions/46704954-8b62-40af-bb3d-b82118ee62db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph
import Theorems.hex_2d.hex_33.Thm_ErdosHajnal_atMostFour
import Theorems.hex_fb.hex_7c.Thm_ErdosHajnal_c5
import Theorems.hex_a8.hex_00.Thm_ErdosHajnal_bull
import Theorems.hex_a5.hex_91.Thm_TenChallenges_challenge_05_r5
import Theorems.hex_0c.hex_f9.Thm_ErdosHajnal_substitution
import Theorems.hex_94.hex_ca.Thm_ErdosHajnal_prime_five_classification

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- The homogeneous partition attached to a nontrivial module `M`: the block of
`none` is `M`, and every vertex outside `M` is its own block. -/
noncomputable def modulePartition {V : Type} (G : SimpleGraph V) (M : Finset V)
    (hM : IsModule G M) (hne : M.Nonempty) :
    HomPartition G (Option {x : V // x ∉ M}) where
  block := fun i => match i with
    | none => M
    | some x => {x.1}
  nonempty := by
    intro i
    match i with
    | none => exact hne
    | some x => exact Finset.singleton_nonempty x.1
  pairwiseDisjoint := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x => exact Finset.disjoint_singleton_right.mpr x.2
    | some x, none => exact Finset.disjoint_singleton_left.mpr x.2
    | some x, some y =>
        rw [Finset.disjoint_singleton]
        intro hxy
        exact hij (congrArg some (Subtype.ext hxy))
  cover := by
    intro v
    by_cases hv : v ∈ M
    · exact ⟨none, hv⟩
    · exact ⟨some ⟨v, hv⟩, by simp⟩
  homogeneous := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact (h a ha).symm
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact fun hc => h a ha hc.symm
    | some x, none =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
    | some x, some y =>
        by_cases hxy : G.Adj x.1 y.1
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy

/-- A graph which is not prime has a module of size between `2` and `|V| - 1`. -/
lemma exists_nontrivial_module {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : ¬ IsPrimeGraph G) :
    ∃ M : Finset V, IsModule G M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V := by
  classical
  by_contra hcon
  apply h
  intro M hM
  by_contra hbad
  have hne : M ≠ ∅ := by
    intro h0
    exact hbad (Or.inl h0)
  have hnu : M ≠ Finset.univ := by
    intro hu
    exact hbad (Or.inr (Or.inl hu))
  have hc1 : M.card ≠ 1 := by
    intro h1
    exact hbad (Or.inr (Or.inr h1))
  have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
  have hlt : M.card < Fintype.card V := by
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (Finset.eq_univ_of_card M h') hnu
  exact hcon ⟨M, hM, by omega, hlt⟩

/-- The Erdős–Hajnal property passes to a graph isomorphic to a graph with the
property. -/
lemma eh_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    ErdosHajnalConjectureFor G → ErdosHajnalConjectureFor H := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro X _ K hK
  have hKG : ¬ G ⊴ K := fun hGK => hK (e.isIndContained'.trans hGK)
  exact h K hKG

/-- The Erdős–Hajnal property is invariant under taking complements. -/
lemma eh_compl {W : Type} [Fintype W] {H : SimpleGraph W} :
    ErdosHajnalConjectureFor H → ErdosHajnalConjectureFor Hᶜ := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro V _ G hG
  have hG' : ¬ H ⊴ Gᶜ := by
    rw [← compl_isIndContained_compl]
    simpa using hG
  have hres := h Gᶜ hG'
  simpa [or_comm] using hres

/-- The bull has the Erdős–Hajnal property with exponent `1/4`. -/
lemma bull_eh : ErdosHajnalConjectureFor bullGraph := by
  refine ⟨(1 : ℝ) / 4, by norm_num, ?_⟩
  intro V _ G hG
  exact bull G hG

end ErdosHajnal

open ErdosHajnal

theorem solution {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 5) : ErdosHajnalConjectureFor H := by
  classical
  rcases lt_or_ge (Fintype.card W) 5 with hlt | hge
  · exact atMostFour H (by omega)
  · have h5 : Fintype.card W = 5 := le_antisymm hW hge
    by_cases hprime : IsPrimeGraph H
    · rcases prime_five_classification H h5 hprime with h | h | h | h
      · obtain ⟨e⟩ := h
        exact eh_of_iso e.symm (by simpa [TenChallenges.statement_05] using
          TenChallenges.challenge_05_r5)
      · obtain ⟨e⟩ := h
        exact eh_of_iso e.symm bull_eh
      · obtain ⟨e⟩ := h
        exact eh_of_iso e.symm c5
      · obtain ⟨e⟩ := h
        exact eh_of_iso e.symm (eh_compl (by simpa [TenChallenges.statement_05] using
          TenChallenges.challenge_05_r5))
    · obtain ⟨M, hM, hM2, hMlt⟩ := exists_nontrivial_module hprime
      have hne : M.Nonempty := Finset.card_pos.mp (by omega)
      let Q : HomPartition H (Option {x : W // x ∉ M}) := modulePartition H M hM hne
      have hcompl : Fintype.card {x : W // x ∉ M} = Fintype.card W - M.card := by
        rw [Fintype.card_subtype_compl (fun x : W => x ∈ M), Fintype.card_coe M]
      have hquot : Fintype.card (Option {x : W // x ∉ M}) ≤ 4 := by
        rw [Fintype.card_option, hcompl, h5]
        omega
      have hparts : ∀ i : Option {x : W // x ∉ M},
          ErdosHajnalConjectureFor (H.induce (Q.block i : Set W)) := by
        intro i
        refine atMostFour (H.induce (Q.block i : Set W)) ?_
        have hc : Fintype.card (↥(Q.block i : Set W)) = (Q.block i).card := by simp
        rw [hc]
        match i with
        | none =>
            show M.card ≤ 4
            omega
        | some x =>
            show ({x.1} : Finset W).card ≤ 4
            simp
      exact substitution H Q (atMostFour Q.quotient hquot) hparts
