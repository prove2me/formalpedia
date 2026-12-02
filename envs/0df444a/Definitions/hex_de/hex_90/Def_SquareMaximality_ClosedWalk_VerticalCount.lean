-- Prove2me | Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
-- name    : SquareMaximality_ClosedWalk_VerticalCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:33:20.890695+00:00
-- url     : https://prove2.me/theorems/de90f841-7c68-5a6b-8313-66adceeae86c
-- title:
--   Vertical Count
-- statement:
--   Definitions and structural lemmas for Vertical Count, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/VerticalCount.lean

import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def VerticalZero {n : ℕ} (ω : Word n) : Prop := (total ω).2 = 0
instance {n : ℕ} (ω : Word n) : Decidable (VerticalZero ω) :=
  inferInstanceAs (Decidable ((total ω).2 = 0))
theorem verticalZero_iff_sign_card_eq {n : ℕ} (ω : Word n) :
    VerticalZero ω ↔ (firstSignSet ω).card = (secondSignSet ω).card := by
  have hfirst := first_sign_sum_eq ω
  have hsecond := second_sign_sum_eq ω
  have hfirstCard := first_sign_sum_card ω
  have hsecondCard := second_sign_sum_card ω
  constructor
  · intro hy
    have hy' : (total ω).2 = 0 := hy
    have hc : ((firstSignSet ω).card : ℤ) = (secondSignSet ω).card := by omega
    exact_mod_cast hc
  · intro hc
    have hc' : ((firstSignSet ω).card : ℤ) = (secondSignSet ω).card := by
      exact_mod_cast hc
    change (total ω).2 = 0
    omega
abbrev EqualCardPairs (n : ℕ) :=
  { p : Finset (Fin n) × Finset (Fin n) // p.1.card = p.2.card }
abbrev CardPairSigma (n : ℕ) :=
  Σ k : Fin (n + 1),
    { s : Finset (Fin n) // s.card = k.1 } × { s : Finset (Fin n) // s.card = k.1 }
def equalCardPairsEquivSigma (n : ℕ) : EqualCardPairs n ≃ CardPairSigma n where
  toFun p := by
    let k : Fin (n + 1) := ⟨p.1.1.card, by
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ p.1.1)⟩
    exact ⟨k, ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩⟩
  invFun p := ⟨(p.2.1.1, p.2.2.1), p.2.1.2.trans p.2.2.2.symm⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩⟩
    dsimp
    have hsk : s.card = k := hs
    subst k
    rfl
def verticalZeroEquivEqualCardPairs (n : ℕ) :
    { ω : Word n // VerticalZero ω } ≃ EqualCardPairs n :=
  (wordEquivSignSets n).subtypeEquiv fun ω => verticalZero_iff_sign_card_eq ω
end ClosedWalk
end SquareMaximality


