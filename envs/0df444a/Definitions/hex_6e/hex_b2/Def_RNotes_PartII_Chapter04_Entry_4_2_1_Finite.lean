-- Prove2me | Definitions.hex_6e.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Finite
-- name    : RNotes_PartII_Chapter04_Entry_4_2_1_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:44:31.707492+00:00
-- url     : https://prove2.me/theorems/6eb2212e-163c-55b9-a647-89cdd85e2eb4
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_1_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_1_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_1_Finite of the rnote repository at 10f18208.

import Definitions.hex_38.hex_0d.Def_RNotes_Foundation_BaileyUnitPair
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_29.hex_3d.Def_RNotes_Upstream_BaileyChain

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.1: the finite Bailey-chain core

The first equality in Entry 4.2.1 is the limit of two applications of the
limiting Bailey lemma to the classical unit pair.  This file records the exact
finite two-step identity before any passage to infinity or continuation in
the parameter `a`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_1

open RNotes
open RNotes.Foundation.BaileyUnitPair

def PairRegular (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ∀ m : ℕ, 1 - a * q ^ m ≠ 0

theorem unitPairRegular_of_pairRegular
    (a q : ℂ) (hreg : PairRegular a q) (N : ℕ) :
    UnitPairRegular a q N := by
  rcases hreg with ⟨hq, ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using ha 0
  · intro m hm _hmN heq
    have hnorm := congrArg norm (sub_eq_zero.mp heq)
    rw [norm_pow, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : m ≠ 0)
    linarith
  · intro m _hm
    exact ha m
  · intro m _hm
    exact finiteQPoch_ne_zero_of_norm_lt_one q q hq hq m
  · intro m _hm
    apply finiteQPoch_ne_zero_of_factors
    intro k
    change 1 - (a * q) * q ^ k ≠ 0
    convert ha (k + 1) using 1 <;> (try rfl)
    rw [pow_succ]
    ring

theorem classicalUnitPair
    (a q : ℂ) (hreg : PairRegular a q) :
    Upstream.Bailey.ChainIsPair a q
      (classicalUnitAlpha a q) classicalUnitBeta := by
  intro n
  exact classicalUnitPair_upTo a q n
    (unitPairRegular_of_pairRegular a q hreg n) n le_rfl

theorem qPochhammer_ne_zero
    (a q : ℂ) (hreg : PairRegular a q) (n : ℕ) :
    Upstream.finiteQPochhammer q n ≠ 0 := by
  change RNotesQseries.qPochhammer q n ≠ 0
  rw [← RNotesQseries.qPoch_q_eq_qPochhammer]
  exact finiteQPoch_ne_zero_of_norm_lt_one q q hreg.1 hreg.1 n

theorem finite_two_step_bailey
    (a q : ℂ) (hreg : PairRegular a q) (N : ℕ) :
    Upstream.Bailey.ChainL2 a q classicalUnitBeta N =
      Upstream.Bailey.Beta a q
        (Upstream.Bailey.ChainD2 a q (classicalUnitAlpha a q)) N := by
  apply Upstream.Bailey.chain_two_step a q
  · intro k
    exact hreg.2 (k + 1)
  · intro k
    exact qPochhammer_ne_zero a q hreg k
  · exact classicalUnitPair a q hreg

theorem chainD2_classicalUnitAlpha
    (a q : ℂ) (n : ℕ) :
    Upstream.Bailey.ChainD2 a q (classicalUnitAlpha a q) n =
      a ^ (2 * n) * q ^ (2 * n ^ 2) * classicalUnitAlpha a q n := by
  unfold Upstream.Bailey.ChainD2
    RNotesQseries.PartII.Ch09.D2
    RNotesQseries.PartII.Ch09.D
  calc
    a ^ n * q ^ (n * n) *
          (a ^ n * q ^ (n * n) * classicalUnitAlpha a q n) =
        (a ^ n * a ^ n) * (q ^ (n * n) * q ^ (n * n)) *
          classicalUnitAlpha a q n := by ring
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 2 <;> ring

theorem chainL_classicalUnitBeta
    (a q : ℂ) (n : ℕ) :
    Upstream.Bailey.ChainL a q classicalUnitBeta n =
      1 / Upstream.finiteQPochhammer q n := by
  unfold Upstream.Bailey.ChainL RNotesQseries.PartII.Ch09.L
  rw [Finset.sum_eq_single 0]
  · simp [classicalUnitBeta]
  · intro b hb hb0
    simp [classicalUnitBeta, hb0]
  · simp

noncomputable def finiteLeft (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    a ^ k * q ^ (k ^ 2) /
      (Upstream.finiteQPochhammer q (N - k) *
        Upstream.finiteQPochhammer q k)

noncomputable def finiteRight (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    a ^ (2 * k) * q ^ (2 * k ^ 2) * classicalUnitAlpha a q k /
      (Upstream.finiteQPochhammer q (N - k) *
        Upstream.finiteQPoch (a * q) q (N + k))

theorem chainL2_classicalUnitBeta
    (a q : ℂ) (N : ℕ) :
    Upstream.Bailey.ChainL2 a q classicalUnitBeta N = finiteLeft a q N := by
  unfold Upstream.Bailey.ChainL2 RNotesQseries.PartII.Ch09.L2
  rw [show RNotesQseries.PartII.Ch09.L a q classicalUnitBeta =
      fun n => 1 / Upstream.finiteQPochhammer q n by
    funext n
    exact chainL_classicalUnitBeta a q n]
  unfold RNotesQseries.PartII.Ch09.L finiteLeft
  apply Finset.sum_congr rfl
  intro k _hk
  ring

theorem beta_chainD2_classicalUnitAlpha
    (a q : ℂ) (N : ℕ) :
    Upstream.Bailey.Beta a q
        (Upstream.Bailey.ChainD2 a q (classicalUnitAlpha a q)) N =
      finiteRight a q N := by
  rw [Upstream.Bailey.beta_eq_sum]
  unfold finiteRight Upstream.Bailey.Term
    RNotesQseries.PartII.Ch09.BaileyTerm
  apply Finset.sum_congr rfl
  intro k _hk
  rw [chainD2_classicalUnitAlpha]

theorem finite_identity
    (a q : ℂ) (hreg : PairRegular a q) (N : ℕ) :
    finiteLeft a q N = finiteRight a q N := by
  rw [← chainL2_classicalUnitBeta, ← beta_chainD2_classicalUnitAlpha]
  exact finite_two_step_bailey a q hreg N

end RNotes.PartII.Chapter04.Entry_4_2_1


