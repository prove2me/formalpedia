-- Prove2me | solution 1 for APFPaper1.Source.Foundation.least_bill_keeps_the_same_records
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T23:55:37.771826+00:00
-- url     : https://prove2.me/submissions/a425ac58-44f4-44f0-ace3-d6d475cb90f9

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Data.Finset.Card
set_option autoImplicit false
open APFOccupantScore.APFPaper1.Source APFOccupantScore.APFPaper5.K1
universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

private theorem kept_subset_of_drawsExactly (tested : D → Prop) (kept : P → Finset Record) (eps : ℝ)
    (hdrawn : ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
    (hbill : (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ))
    (p q : P) (S : Finset D)
    (hp : DrawsExactly maintained sufficient usesToRealize tested p S)
    (hq : SourceServes maintained sufficient usesToRealize q S) :
    kept p ⊆ kept q := by
  intro a ha
  have hmem : a ∈ maintained p := by
    rw [hbill.1 p]
    exact Finset.mem_coe.mpr ha
  obtain ⟨T, _, ht, hpT, hneed⟩ := hdrawn p a hmem
  have hsub : T ⊆ S := fun d hd => hp.2 d (ht d hd) (hpT d hd)
  have hqT : SourceServes maintained sufficient usesToRealize q T := fun d hd => hq d (hsub hd)
  have hmemq : a ∈ maintained q := hneed q hqT
  rw [hbill.1 q] at hmemq
  exact Finset.mem_coe.mp hmemq

theorem solution (tested : D → Prop) (kept : P → Finset Record) (eps : ℝ)
    (hdrawn : ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
    (hbill : (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ)) (heps : 0 < eps)
    (p q : P) (S : Finset D)
    (hp : DrawsExactly maintained sufficient usesToRealize tested p S)
    (hq : SourceServes maintained sufficient usesToRealize q S)
    (hle : (calibration (wholeResource q) : ℝ) ≤ (calibration (wholeResource p) : ℝ)) :
    maintained q = maintained p := by
  have hsub := kept_subset_of_drawsExactly wholeResource calibration maintained sufficient
    usesToRealize tested kept eps hdrawn hbill p q S hp hq
  rw [hbill.2 q, hbill.2 p] at hle
  have hcardR : ((kept q).card : ℝ) ≤ ((kept p).card : ℝ) := le_of_mul_le_mul_left hle heps
  have hcard : (kept q).card ≤ (kept p).card := by exact_mod_cast hcardR
  have heq : kept p = kept q := Finset.eq_of_subset_of_card_le hsub hcard
  rw [hbill.1 q, hbill.1 p, heq]
end
