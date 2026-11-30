-- Prove2me | solution 1 for APFPaper5.K2.source_counted_hold_package
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-11-16T20:49:47.679417+00:00
-- url     : https://prove2.me/submissions/9ea6e9d9-426c-4384-abf5-f5a4dfe23fb5

import Definitions.hex_d7.hex_7d.Def_APFPaper5_K2_holds_keep_table_Vocabulary
/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K2_holds_keep_table
title: Holds keep K1's table: so a hold keeps the cost of every class, its reverse is its inverse, and the combinations of holds no score can see are closed under holds before, holds after and reversal
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-15 13:23 HST, "yes, hold keeps table", in answer to this seat's question "Does a
 hold keep K1's table, meaning two distinctions score the same as the two they are rearranged from?"
 (RULING_hold_keeps_table_2026-11-15). From that time KeepsTable is an ADOPTED READING of a hold. It remains
 a hypothesis of every Lean theorem that uses it, and FOUNDATION_INPUTS is unchanged.
source: Paper 5 Supplement v7.33:410-420 (orientation closure), 723-737 and 790-811 (the metric adjoint; a
 score family that is context saturated and adjoint saturated has a two-sided adjoint-stable null ideal),
 866-890 (the quotient is an involutive algebra). Def_APFPaper5_K2_HoldScore, Thm_APFPaper5_K2_hold_score.
 This seat's Thm_APFPaper5_K1_identity_exchange (the ruled score of a counted family: symmetric, with a
 faithful nonnegative diagonal).
consumes_inputs: none. No declared input is used as a hypothesis and none is proved.
definition: HoldKeepsLedger G sigma, five statements about a rearrangement and a table: the hold keeps K1's
 form; the score through it is K1's form with the inverse on the test side; reversing the two ends with the
 inverse in the channel gives the same score; the cost of what it makes of any class is not negative; and
 is zero only for the zero class.
theorems:
 - (keepsTable_id, keepsTable_comp, keepsTable_symm) doing nothing keeps the table; two holds that keep it,
   one after the other, keep it; the inverse of one that keeps it keeps it.
 - (hold_keeps_cost) a hold that keeps the table keeps the cost of every class.
 - (holdScoreNull_before) a combination of holds no score can see stays unseen when one hold is put before
   every hold in it. No hypothesis.
 - (holdScoreNull_after_of_keeps) and when a hold that keeps the table is put after every hold in it.
 - (holdScoreNull_reverse_of_keeps) and, for a symmetric table and holds that keep it, when every hold in
   it is replaced by its inverse.
 - (hold_keeping_table_package) for a symmetric table with a faithful nonnegative diagonal, a hold that
   keeps it satisfies HoldKeepsLedger.
 - (source_counted_hold_package) so does a hold that keeps the ruled score of a counted family on source
   data of the declared forms, for any cost of records that is never negative.
reading: for holds, the combinations no score can see form what Paper 5 calls a two-sided adjoint-stable
 ideal, and the adjoint of a hold is its inverse. That is K2's involutive quotient, for holds.
not claimed:
 - That the adopted reading follows from the declared inputs. It is the author's reading of a hold.
 - That the reverse of a hold is an admitted word. The inverse rearrangement exists as a map of classes;
   whether a word of the world runs as it is not typed.
 - Anything about words that are not holds, or about sides. A side does not enter the score.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
   derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Theorems.hex_be.hex_1f.Thm_APFPaper5_K2_rearrangesFamily_id
import Theorems.hex_71.hex_ba.Thm_APFPaper5_K2_rearrangesFamily_comp
import Theorems.hex_7d.hex_f5.Thm_APFPaper5_K2_nothingDrawn_of_rearranges
import Theorems.hex_87.hex_56.Thm_APFPaper5_K2_exists_rearranges_of_nothingDrawn
import Theorems.hex_c9.hex_4d.Thm_APFPaper5_K2_heldAfter_id
import Theorems.hex_fe.hex_88.Thm_APFPaper5_K2_heldAfter_comp
import Theorems.hex_97.hex_2a.Thm_APFPaper5_K2_heldAfter_add
import Theorems.hex_5a.hex_fb.Thm_APFPaper5_K2_heldAfter_smul
import Theorems.hex_7f.hex_7c.Thm_APFPaper5_K2_heldAfter_markClass
import Theorems.hex_22.hex_ee.Thm_APFPaper5_K2_holdScore_id
import Theorems.hex_11.hex_47.Thm_APFPaper5_K2_holdScore_marks
import Theorems.hex_72.hex_f8.Thm_APFPaper5_K2_holdScore_isBilinear
import Theorems.hex_fd.hex_3e.Thm_APFPaper5_K2_holdScore_eq_sum
import Theorems.hex_c0.hex_08.Thm_APFPaper5_K2_reverse_is_inverse_of_keeps
import Theorems.hex_95.hex_fb.Thm_APFPaper5_K2_keeps_of_reverse_is_inverse
import Theorems.hex_c0.hex_0d.Thm_APFPaper5_K2_reverse_is_inverse_iff_keeps
import Theorems.hex_00.hex_c5.Thm_APFPaper5_K2_tableForm_heldAfter_of_keeps
import Theorems.hex_ba.hex_09.Thm_APFPaper5_K2_ends_reversed_of_keeps
import Theorems.hex_bb.hex_e9.Thm_APFPaper5_K2_keepsTable_diag
import Theorems.hex_09.hex_ae.Thm_APFPaper5_K2_not_keepsTable_of_diag_ne
import Theorems.hex_b4.hex_96.Thm_APFPaper5_K2_holdScoreNull_iff_tables
import Theorems.hex_ba.hex_f5.Thm_APFPaper5_K2_source_hold_score_marks
import Theorems.hex_eb.hex_97.Thm_APFPaper5_K2_source_hold_ends_reversed

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2

universe uI uK
variable {ι : Type uI}

/-! ### The holds that keep the table -/

theorem keepsTable_id_p2mProof (G : ι → ι → ℝ) : KeepsTable G id := fun _ _ => rfl

theorem keepsTable_comp_p2mProof (G : ι → ι → ℝ) (s₁ s₂ : ι → ι) (h₁ : KeepsTable G s₁)
    (h₂ : KeepsTable G s₂) : KeepsTable G (s₁ ∘ s₂) :=
  fun a b => (h₁ (s₂ a) (s₂ b)).trans (h₂ a b)

theorem keepsTable_symm_p2mProof (G : ι → ι → ℝ) (sigma : Equiv.Perm ι) (h : KeepsTable G sigma) :
    KeepsTable G sigma.symm := by
  intro a b
  have e := h (sigma.symm a) (sigma.symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact e.symm

section
variable [Fintype ι]

/-- A hold that keeps the table keeps the cost of every class. -/
theorem hold_keeps_cost_p2mProof (G : ι → ι → ℝ) (sigma : Equiv.Perm ι) (hk : KeepsTable G sigma)
    (x : ι → ℝ) : tableForm G (heldAfter sigma x) (heldAfter sigma x) = tableForm G x x :=
  tableForm_heldAfter_of_keeps G sigma hk x x

/-! ### The combinations no score can see, under holds before, holds after and reversal -/

theorem holdScoreNull_before_p2mProof {κ : Type uK} [Fintype κ] (G : ι → ι → ℝ) (coef : κ → ℝ)
    (s : κ → ι → ι) (r : ι → ι) (h : HoldScoreNull G coef s) :
    HoldScoreNull G coef (fun k => r ∘ s k) :=
  fun x y => h (heldAfter r x) y

theorem holdScoreNull_after_of_keeps_p2mProof {κ : Type uK} [Fintype κ] (G : ι → ι → ℝ) (coef : κ → ℝ)
    (s : κ → ι → ι) (t : Equiv.Perm ι) (hk : KeepsTable G t) (h : HoldScoreNull G coef s) :
    HoldScoreNull G coef (fun k => s k ∘ t) := by
  intro x y
  have e : ∀ k, holdScore G (s k ∘ t) x y = holdScore G (s k) x (heldAfter t.symm y) := by
    intro k
    exact reverse_is_inverse_of_keeps G t hk (heldAfter (s k) x) y
  simp only [e]
  exact h x (heldAfter t.symm y)

theorem holdScoreNull_reverse_of_keeps_p2mProof {κ : Type uK} [Fintype κ] (G : ι → ι → ℝ)
    (hG : ∀ i j, G i j = G j i) (coef : κ → ℝ) (s : κ → Equiv.Perm ι)
    (hk : ∀ k, KeepsTable G (s k)) (h : HoldScoreNull G coef (fun k => (s k : ι → ι))) :
    HoldScoreNull G coef (fun k => ((s k).symm : ι → ι)) := by
  intro x y
  have e : ∀ k, holdScore G ((s k).symm : ι → ι) x y = holdScore G (s k) y x := by
    intro k
    exact (ends_reversed_of_keeps G hG (s k) (hk k) y x).symm
  simp only [e]
  exact h y x

/-! ### What the adopted reading gives, in one statement -/



theorem hold_keeping_table_package_p2mProof (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (hf : FaithfulNonnegDiagonal (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G)
      (LinearEquiv.refl ℝ (ι → ℝ)))
    (sigma : Equiv.Perm ι) (hk : KeepsTable G sigma) : HoldKeepsLedger G sigma := by
  obtain ⟨hnn, hz⟩ := hf
  refine ⟨tableForm_heldAfter_of_keeps G sigma hk, reverse_is_inverse_of_keeps G sigma hk,
    ends_reversed_of_keeps G hG sigma hk, fun x => ?_, fun x hx => ?_⟩
  · rw [tableForm_heldAfter_of_keeps G sigma hk x x]
    exact hnn x
  · rw [tableForm_heldAfter_of_keeps G sigma hk x x] at hx
    exact hz x hx

end

/-! ### On source data of the declared forms, for the ruled score of a counted family -/

section
open APFPaper1 APFPaper1.Source
variable {D P R Record : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq D]
  [Fintype Record]

theorem source_counted_hold_package_p2mProof (w : Record → ℝ) (hw : ∀ a, 0 ≤ w a) (wholeResource : P → R)
    (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop) (C : ℝ) (dist : ι' → D)
    (h : SourceCounted w wholeResource calibration maintained sufficient usesToRealize tested C dist)
    (sigma : Equiv.Perm ι')
    (hk : KeepsTable (sourcePartyScore w maintained sufficient usesToRealize dist) sigma) :
    HoldKeepsLedger (sourcePartyScore w maintained sufficient usesToRealize dist) sigma :=
  hold_keeping_table_package_p2mProof _ (sourcePartyScore_symm w maintained sufficient usesToRealize dist)
    (source_counted_family_meets_all_of_K1_with_identity_exchange w hw wholeResource calibration
      maintained sufficient usesToRealize tested C dist h).2.2.2.1 sigma hk

end

end APFPaper5.K2


universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4 apfNative_u_5
theorem solution :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  {ι' : Type apfNative_u_5} [inst : Fintype.{apfNative_u_5} ι'] [inst_1 : DecidableEq.{apfNative_u_5 + 1} ι']
  [inst_2 : DecidableEq.{apfNative_u_1 + 1} D] [inst_3 : Fintype.{apfNative_u_4} Record] (w : Record → Real)
  (hw :
    ∀ (a : Record),
      @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (w a))
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (tested : D → Prop) (C : Real) (dist : ι' → D)
  (h :
    @APFPaper5.K1.SourceCounted.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_4, apfNative_u_5} D P R Record
      ι' inst inst_1 inst_2 w wholeResource calibration maintained sufficient usesToRealize tested C dist)
  (sigma : Equiv.Perm.{apfNative_u_5 + 1} ι')
  (hk :
    @APFPaper5.K2.KeepsTable.{apfNative_u_5} ι'
      (@APFPaper5.K1.sourcePartyScore.{apfNative_u_1, apfNative_u_2, apfNative_u_4, apfNative_u_5} D P Record ι' inst
        inst_1 inst_2 inst_3 w maintained sufficient usesToRealize dist)
      (@DFunLike.coe.{apfNative_u_5 + 1, apfNative_u_5 + 1, apfNative_u_5 + 1} (Equiv.Perm.{apfNative_u_5 + 1} ι') ι'
        (fun (x : ι') => ι')
        (@EquivLike.toFunLike.{apfNative_u_5 + 1, apfNative_u_5 + 1, apfNative_u_5 + 1}
          (Equiv.Perm.{apfNative_u_5 + 1} ι') ι' ι' (@Equiv.instEquivLike.{apfNative_u_5 + 1, apfNative_u_5 + 1} ι' ι'))
        sigma)),
  @APFPaper5.K2.HoldKeepsLedger.{apfNative_u_5} ι' inst
    (@APFPaper5.K1.sourcePartyScore.{apfNative_u_1, apfNative_u_2, apfNative_u_4, apfNative_u_5} D P Record ι' inst
      inst_1 inst_2 inst_3 w maintained sufficient usesToRealize dist)
    sigma := by
  exact @APFPaper5.K2.source_counted_hold_package_p2mProof
