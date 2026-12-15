-- Prove2me | Definitions.hex_ef.hex_f1.Def_NCTBatch209
-- name    : NCTBatch209
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:46:31.79892+00:00
-- url     : https://prove2.me/theorems/eff165cb-9ff9-5f2d-8e9f-26cb2ea8bb92
-- title:
--   Typed quotient checks and honest auxiliary answers
-- statement:
--   The quotient predicate compares the typed answer blocks using bounded codes. Honest auxiliary answers satisfy these checks, and the transport identities identify their Pauli components.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/BoundedAnswerCoding.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.TypedQuotientPredicate, MIPRE.Foundations.Introspection.HonestCompleteAux, MIPRE.Foundations.Introspection.HonestPauliEdges, MIPRE.Foundations.Introspection.ParsedPauliTransport.

import Definitions.hex_58.hex_85.Def_NCTBatch202
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.Introspection.TypedQuotientPredicate -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Quotient hiding comparisons in the complete typed predicate

The quotient comparisons accept every legacy accepted tuple. Deterministic
answer decoding restores legacy acceptance on every raw question and answer,
including consistency loops and both orientations of auxiliary edges.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryQuotient
open Classical
set_option backward.isDefEq.respectTransparency false
variable {PauliType PauliAnswer F A : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Decode only dual coordinates, with the CL function selected by question side. -/
def decodeAnswer (L : Bool → CL.CLFun F (ι) ℓ) :
    QuestionType PauliType ℓ → ParsedAnswer (ι → F) A PauliAnswer →
      ParsedAnswer (ι → F) A PauliAnswer
  | .inr (_, w), .read y yp a => .read y (AuxiliaryDual.decodeDual (L w) y yp) a
  | .inr (_, w), .hide y yp x => .hide y (AuxiliaryDual.decodeDual (L w) y yp) x
  | _, a => a

/-- Decoding preserves the answer constructor and hence the format check. -/
@[simp] theorem fits_decodeAnswer (L : Bool → CL.CLFun F (ι) ℓ)
    (t : QuestionType PauliType ℓ) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    TypedPredicate.fits t (decodeAnswer L t a) = TypedPredicate.fits t a := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> rfl
  · cases t <;> cases a <;> rfl

/-- The directed tests with the two exact dual comparisons replaced by quotient comparisons. -/
def directed (L : Bool → CL.CLFun F (ι) ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → (ι) → F)
    (D : ((ι) → F) → ((ι) → F) → A → A → Bool) :
    QuestionType PauliType ℓ → QuestionType PauliType ℓ →
      ParsedAnswer ((ι) → F) A PauliAnswer → ParsedAnswer ((ι) → F) A PauliAnswer → Bool
  | .inl p, .inr (.sample, _), .pauli a, .pair z _ =>
      if p = Z then decide (projectPauli a = z) else true
  | .inr (.introspect, w), .inr (.sample, v), .pair y a, .pair z b =>
      if w = v then decide (CLChecks.sampling (L w) (y, a) (z, b)) else true
  | .inr (.introspect, w), .inr (.read, v), .pair y a, .read z zp b =>
      if w = v then decide (CLChecks.reading (y, a) (z, zp, b)) else true
  | .inr (.hide k, w), .inr (.read, v), .hide y yp x, .read z zp a =>
      if w = v ∧ k.val + 1 = ℓ then decide (CLChecks.hidingRead (L w) (y, yp, x) (z, zp, a))
      else true
  | .inr (.hide k, w), .inr (.hide j, v), .hide y yp x, .hide z zp t =>
      if w = v ∧ k.val + 1 = j.val then
        decide (hidingNext (L w) k.val (y, yp, x) (z, zp, t)) else true
  | .inl p, .inr (.hide k, w), .pauli a, .hide y yp x =>
      if p = X ∧ k.val = 0 then decide (hidingPauli (L w) (projectPauli a) (y, yp, x))
      else true
  | .inr (.introspect, false), .inr (.introspect, true), .pair x a, .pair y b => D x y a b
  | _, _, _, _ => true

variable (L : Bool → CL.CLFun F (ι) ℓ) (X Z : PauliType)
  (project : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)

/-- Every legacy directed comparison implies the quotient comparison. -/
theorem directed_of_legacy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (t u : QuestionType PauliType ℓ) (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : TypedPredicate.directed L X Z project D t u a b = true) :
    directed L X Z project D t u a b = true := by
  fun_cases directed L X Z project D t u a b <;>
    simp_all only [TypedPredicate.directed, ↓reduceIte, and_self, decide_eq_true_eq]
  · exact hidingNext_of_legacy (hL _) _ _ _ h
  · exact hidingPauli_of_legacy (hL _) _ _ h

/-- Every quotient directed comparison becomes a legacy comparison after decoding. -/
theorem directed_sound (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (t u : QuestionType PauliType ℓ) (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : directed L X Z project D t u a b = true) :
    TypedPredicate.directed L X Z project D t u (decodeAnswer L t a) (decodeAnswer L u b) =
      true := by
  fun_cases directed L X Z project D t u a b <;>
    simp_all only [directed, TypedPredicate.directed, decodeAnswer, CLChecks.reading,
      ↓reduceIte, and_self, decide_eq_true_eq]
  case case7 => exact hidingRead_sound (hL _) _ _ h
  case case9 =>
    apply hidingNext_sound (hL _) _ _ _ h
    omega
  case case11 =>
    apply hidingPauli_sound (hL _) _ _ _ h
    omega
  case case14 =>
    split <;> try rfl
    all_goals cases a <;> cases b <;> simp_all [-Bool.forall_bool]
    all_goals
      rename_i hbad
      exfalso
      apply hbad <;> rfl

/-- Complete typed predicate with quotient hiding comparisons. All format,
consistency, Pauli and source-game checks are unchanged. -/
def check (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (t u : QuestionType PauliType ℓ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer) : Bool :=
  TypedPredicate.fits t a && TypedPredicate.fits u b &&
    (if t = u then decide (a = b) else true) &&
    (match t, u, a, b with
      | .inl p, .inl q, .pauli x, .pauli y => DP p q x y
      | _, _, _, _ => true) &&
    directed L X Z project D t u a b && directed L X Z project D u t b a

/-- Legacy acceptance always implies quotient acceptance, including both orientations. -/
theorem check_of_legacy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (t u : QuestionType PauliType ℓ) (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : TypedPredicate.check L X Z project D DP t u a b = true) :
    check L X Z project D DP t u a b = true := by
  simp only [check, TypedPredicate.check, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, directed_of_legacy L X Z project D hL t u a b h.1.2⟩,
    directed_of_legacy L X Z project D hL u t b a h.2⟩
  rcases t with p | ⟨t,w⟩ <;> rcases u with q | ⟨u,v⟩ <;> cases a <;> cases b <;>
    exact h.1.1.2

/-- Every accepted quotient tuple is accepted by the legacy predicate after decoding.
This statement covers every raw answer, rather than only sampler outputs. -/
theorem check_sound (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (t u : QuestionType PauliType ℓ) (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : check L X Z project D DP t u a b = true) :
    TypedPredicate.check L X Z project D DP t u (decodeAnswer L t a) (decodeAnswer L u b) =
      true := by
  simp only [check, TypedPredicate.check, Bool.and_eq_true, fits_decodeAnswer] at h ⊢
  refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, ?_⟩,
    directed_sound L X Z project D hL t u a b h.1.2⟩,
    directed_sound L X Z project D hL u t b a h.2⟩
  · by_cases htu : t = u
    · subst u
      have hab : a = b := of_decide_eq_true (by simpa only [↓reduceIte] using h.1.1.1.2)
      subst b
      simp
    · simp [htu]
  · rcases t with p | ⟨t,w⟩ <;> rcases u with q | ⟨u,v⟩ <;> cases a <;> cases b <;>
      exact h.1.1.2

end MIPRE.Introspection.AuxiliaryQuotient

end
end

/- MIPRE.Foundations.Introspection.HonestCompleteAux -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The complete honest auxiliary measurement family

All auxiliary vertices use one common register/source space. The graph and
predicate are the actual restrictions of the typed introspection construction,
including every Hide level, Read, Sample, Introspect, and consistency loops.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A PA P : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype PA] [DecidableEq P] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

abbrev AuxQuestion (ℓ : ℕ) := AuxType ℓ × Bool

def auxOp (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (t : AuxQuestion ℓ) : ParsedAnswer (ι → F) A PA →
      Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ :=
  match t.1 with
  | .introspect => parsedCoreOp L D R (false, t.2)
  | .sample => parsedCoreOp L D R (true, t.2)
  | .read => parsedReadOp L D R t.2 (hL t.2)
  | .hide k => parsedHideOp L D R t.2 k.val (hL t.2)

theorem auxOp_isPVM (hL : ∀ w, (L w).SupportedOn Finset.univ) (t : AuxQuestion ℓ) :
    IsPVM (auxOp (PA := PA) L D R hL t) := by
  rcases t with ⟨t, w⟩
  cases t
  · exact parsedCoreOp_isPVM L D R _
  · exact parsedCoreOp_isPVM L D R _
  · exact parsedReadOp_isPVM L D R _ _
  · exact parsedHideOp_isPVM L D R _ _ _

theorem parsedCore_core_commute (hR : R.IsPCC) (t u : CoreType)
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedCoreOp L D R t a) (parsedCoreOp L D R u b) := by
  cases a <;> cases b <;> simp only [parsedCoreOp, Commute.zero_left, Commute.zero_right]
  exact coreOp_commute L D R hR t u _ _

theorem parsedCore_core_reject_zero (hR : R.IsPCC) (hval : R.value = 1)
    (X Z : P) (projectPauli : PA → ι → F) (DP : P → P → PA → PA → Bool)
    (t u : CoreType) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP (coreType t) (coreType u) a b = false) :
    parsedCoreOp L D R t a * parsedCoreOp L D R u b = 0 := by
  cases a <;> cases b <;> simp only [parsedCoreOp, zero_mul, mul_zero]
  apply coreOp_reject_zero L D R hR hval t u
  rwa [coreCheck_eq L D X Z projectPauli DP]

theorem auxCheck_swap (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (t u : AuxQuestion ℓ)
    (a b : ParsedAnswer (ι → F) A PA) :
    TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr u) a b =
      TypedPredicate.check L X Z projectPauli D DP (.inr u) (.inr t) b a := by
  by_cases ht : t = u <;> by_cases hab : a = b <;>
    simp [TypedPredicate.check, ht, hab, eq_comm, Bool.and_comm, Bool.and_left_comm]

theorem auxOp_nonzero_fits (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (t : AuxQuestion ℓ) (a : ParsedAnswer (ι → F) A PA)
    (ha : auxOp L D R hL t a ≠ 0) : TypedPredicate.fits (.inr t : QuestionType P ℓ) a = true := by
  rcases t with ⟨t, w⟩
  cases t <;> cases a <;>
    simp_all only [auxOp, parsedCoreOp, parsedReadOp, parsedHideOp, ne_eq,
      not_true_eq_false, TypedPredicate.fits]

theorem auxCheck_self (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (t : AuxQuestion ℓ)
    (a : ParsedAnswer (ι → F) A PA)
    (ha : TypedPredicate.fits (.inr t : QuestionType P ℓ) a = true) :
    TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr t) a a = true := by
  rcases t with ⟨t, w⟩
  cases t <;> cases w <;> cases a <;>
    simp_all [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed]

theorem auxOp_self_reject_zero (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (X Z : P) (projectPauli : PA → ι → F) (DP : P → P → PA → PA → Bool)
    (t : AuxQuestion ℓ) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr t) a b = false) :
    auxOp L D R hL t a * auxOp L D R hL t b = 0 := by
  by_cases hab : a = b
  · subst b
    have hz : auxOp L D R hL t a = 0 := by
      by_contra hn
      have hh := auxCheck_self L D X Z projectPauli DP t a (auxOp_nonzero_fits L D R hL t a hn)
      rw [hr] at hh
      cases hh
    rw [hz, zero_mul]
  · exact (auxOp_isPVM L D R hL t).orthogonal hab

theorem auxOp_oriented_commute (hL : ∀ w, (L w).SupportedOn Finset.univ) (hR : R.IsPCC)
    (E : P → P → Bool) (X Z : P) (t u : AuxQuestion ℓ)
    (he : TypeGraph.oriented E X Z (.inr t) (.inr u) = true)
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (auxOp L D R hL t a) (auxOp L D R hL u b) := by
  rcases t with ⟨t, w⟩
  rcases u with ⟨u, v⟩
  cases t <;> cases u <;> simp only [TypeGraph.oriented, decide_eq_true_eq, Bool.false_eq_true] at he
  · exact parsedCore_core_commute L D R hR _ _ a b
  · subst v
    exact parsedCore_read_commute L D R w (hL w) a b
  · subst v
    exact parsedCore_core_commute L D R hR _ _ a b
  · rcases he with ⟨rfl, hk⟩
    exact parsedHide_read_commute L D R _ _ (by omega) (hL _) a b
  · rcases he with ⟨rfl, hk⟩
    dsimp only [auxOp]
    rw [← hk]
    exact parsedHide_next_commute L D R _ _ (hL _) a b

theorem auxOp_oriented_reject_zero (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (hR : R.IsPCC) (hval : R.value = 1) (E : P → P → Bool) (X Z : P)
    (projectPauli : PA → ι → F) (DP : P → P → PA → PA → Bool) (t u : AuxQuestion ℓ)
    (he : TypeGraph.oriented E X Z (.inr t) (.inr u) = true)
    (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr u) a b = false) :
    auxOp L D R hL t a * auxOp L D R hL u b = 0 := by
  rcases t with ⟨t, w⟩
  rcases u with ⟨u, v⟩
  cases t <;> cases u <;> simp only [TypeGraph.oriented, decide_eq_true_eq, Bool.false_eq_true] at he
  · exact parsedCore_core_reject_zero L D R hR hval X Z projectPauli DP _ _ a b hr
  · subst v
    exact parsedCore_read_reject_zero L D R X Z projectPauli DP w (hL w) a b hr
  · subst v
    exact parsedCore_core_reject_zero L D R hR hval X Z projectPauli DP _ _ a b hr
  · rcases he with ⟨rfl, hk⟩
    exact parsedHide_read_reject_zero L D R X Z projectPauli DP _ _ hk (hL _) a b hr
  · rcases he with ⟨rfl, hk⟩
    exact parsedHide_next_reject_zero L D R X Z projectPauli DP _ _ _ hk (hL _) a b hr

theorem auxOp_commute (hL : ∀ w, (L w).SupportedOn Finset.univ) (hR : R.IsPCC)
    (E : P → P → Bool) (X Z : P) (t u : AuxQuestion ℓ)
    (he : TypeGraph.Adj E X Z (.inr t) (.inr u))
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (auxOp L D R hL t a) (auxOp L D R hL u b) := by
  simp only [TypeGraph.Adj, TypeGraph.adj, Bool.or_eq_true, decide_eq_true_eq, Sum.inr.injEq] at he
  rcases he with (he | he) | he
  · subst u; exact pvm_commute (auxOp_isPVM L D R hL t) a b
  · exact auxOp_oriented_commute L D R hL hR E X Z t u he a b
  · exact (auxOp_oriented_commute L D R hL hR E X Z u t he b a).symm

theorem auxOp_reject_zero (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (hR : R.IsPCC) (hval : R.value = 1) (E : P → P → Bool) (X Z : P)
    (projectPauli : PA → ι → F) (DP : P → P → PA → PA → Bool) (t u : AuxQuestion ℓ)
    (he : TypeGraph.Adj E X Z (.inr t) (.inr u))
    (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr u) a b = false) :
    auxOp L D R hL t a * auxOp L D R hL u b = 0 := by
  have hc := auxOp_commute L D R hL hR E X Z t u he a b
  simp only [TypeGraph.Adj, TypeGraph.adj, Bool.or_eq_true, decide_eq_true_eq, Sum.inr.injEq] at he
  rcases he with (he | he) | he
  · subst u; exact auxOp_self_reject_zero L D R hL X Z projectPauli DP t a b hr
  · exact auxOp_oriented_reject_zero L D R hL hR hval E X Z projectPauli DP t u he a b hr
  · rw [hc.eq]
    apply auxOp_oriented_reject_zero L D R hL hR hval E X Z projectPauli DP u t he b a
    rwa [auxCheck_swap L D X Z projectPauli DP]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestPauliEdges -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Honest Pauli anchor edges on every parsed answer

The X and Z effects below are the genuine full-register basis measurements.
They leave the original strategy's auxiliary register unchanged. This file
connects them to the same parsed Sample and Hide effects used in the complete
auxiliary construction, including all malformed answer constructors.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section Parsed
variable {I V A PA : Type*} [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype A] [Fintype PA]

def parsedPauliOp (M : PA → Matrix I I ℂ) : ParsedAnswer V A PA → Matrix I I ℂ
  | .pauli a => M a
  | _ => 0

theorem parsedPauliOp_isPVM (M : PA → Matrix I I ℂ) (hM : IsPVM M) :
    IsPVM (parsedPauliOp (V := V) (A := A) M) where
  isSelfAdjoint a := by
    cases a <;> simp only [parsedPauliOp, conjTranspose_zero]
    exact hM.isSelfAdjoint _
  idem a := by
    cases a <;> simp only [parsedPauliOp, zero_mul]
    exact hM.idem _
  sum_eq_one := by
    calc
      _ = ∑ a : PA, M a := by
        symm
        apply Fintype.sum_of_injective (fun a => (ParsedAnswer.pauli a : ParsedAnswer V A PA))
          (by intro a b h; simpa using h)
        · intro a ha
          cases a with
          | pauli a => exact (ha ⟨a, rfl⟩).elim
          | pair y a => rfl
          | read y yp a => rfl
          | hide y yp x => rfl
        · intro a; rfl
      _ = 1 := hM.sum_eq_one
end Parsed

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

def pauliXOp (x : ι → F) : Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ :=
  proj wX x ⊗ₖ (1 : Matrix (Fin R.d) (Fin R.d) ℂ)

theorem pauliXOp_isPVM : IsPVM (pauliXOp L D R) where
  isSelfAdjoint x := by simp [pauliXOp, conjTranspose_kronecker, proj_conjTranspose isWeylFamily_wX]
  idem x := by simp [pauliXOp, ← mul_kronecker_mul, proj_mul_proj isWeylFamily_wX]
  sum_eq_one := by
    simp only [pauliXOp]
    rw [← sum_kronecker_left, sum_proj isWeylFamily_wX, one_kronecker_one]

theorem pauliZOp_isPVM : IsPVM (pauliZOp L D R) where
  isSelfAdjoint x := by
    rw [pauliZOp, conjTranspose_kronecker, (readout_isPVM id).isSelfAdjoint, conjTranspose_one]
  idem x := by rw [pauliZOp, ← mul_kronecker_mul, (readout_isPVM id).idem, one_mul]
  sum_eq_one := by
    simp only [pauliZOp]
    rw [← sum_kronecker_left, (readout_isPVM id).sum_eq_one, one_kronecker_one]

def parsedPauliXOp : ParsedAnswer (ι → F) A (ι → F) →
    Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ := parsedPauliOp (pauliXOp L D R)

def parsedPauliZOp : ParsedAnswer (ι → F) A (ι → F) →
    Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ := parsedPauliOp (pauliZOp L D R)

theorem parsedPauliXOp_isPVM : IsPVM (parsedPauliXOp L D R) :=
  parsedPauliOp_isPVM _ (pauliXOp_isPVM L D R)

theorem parsedPauliZOp_isPVM : IsPVM (parsedPauliZOp L D R) :=
  parsedPauliOp_isPVM _ (pauliZOp_isPVM L D R)

theorem parsedPauliX_hide_commute (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A (ι → F)) :
    Commute (parsedPauliXOp L D R a) (parsedHideOp L D R w 0 h b) := by
  cases a <;> cases b <;> simp only [parsedPauliXOp, parsedPauliOp, parsedHideOp,
    Commute.zero_left, Commute.zero_right]
  exact kronecker_commute (pauliX_hideOp_zero_commute _ h _ _) (Commute.refl _)

theorem parsedPauliZ_sample_commute (w : Bool) (a b : ParsedAnswer (ι → F) A (ι → F)) :
    Commute (parsedPauliZOp L D R a) (parsedCoreOp L D R (true, w) b) := by
  cases a <;> cases b <;> simp only [parsedPauliZOp, parsedPauliOp, parsedCoreOp,
    Commute.zero_left, Commute.zero_right]
  exact pauliZ_sample_commute L D R w _ _

theorem check_pauli_aux_swap {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (p : P) (t : AuxType ℓ × Bool)
    (a b : ParsedAnswer (ι → F) A (ι → F)) :
    TypedPredicate.check L X Z id D DP (.inl p) (.inr t) a b =
      TypedPredicate.check L X Z id D DP (.inr t) (.inl p) b a := by
  simp [TypedPredicate.check, Bool.and_comm, Bool.and_left_comm]

theorem parsedPauliX_hide_reject_zero {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (k : Fin ℓ) (hk : k.val = 0) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A (ι → F))
    (hr : TypedPredicate.check L X Z id D DP (.inl X) (.inr (.hide k, w)) a b = false) :
    parsedPauliXOp L D R a * parsedHideOp L D R w 0 h b = 0 := by
  cases a <;> cases b <;> simp only [parsedPauliXOp, parsedPauliOp, parsedHideOp, zero_mul, mul_zero]
  rename_i x y yp t
  change (proj wX x ⊗ₖ (1 : Matrix (Fin R.d) _ ℂ)) * (hideOp (L w) 0 h (y, yp, t) ⊗ₖ 1) = 0
  rw [← mul_kronecker_mul, hideOp_zero_eq_firstHideOp,
    firstHide_typed_reject_zero L X Z D DP w k hk x (y, yp, t) hr, zero_kronecker]

theorem parsedPauliZ_sample_reject_zero {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (a b : ParsedAnswer (ι → F) A (ι → F))
    (hr : TypedPredicate.check L X Z id D DP (.inl Z) (.inr (.sample, w)) a b = false) :
    parsedPauliZOp L D R a * parsedCoreOp L D R (true, w) b = 0 := by
  cases a <;> cases b <;> simp only [parsedPauliZOp, parsedPauliOp, parsedCoreOp, zero_mul, mul_zero]
  exact sample_typed_reject_zero L D R X Z DP w _ _ hr

theorem parsedHide_pauliX_reject_zero {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (k : Fin ℓ) (hk : k.val = 0) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A (ι → F))
    (hr : TypedPredicate.check L X Z id D DP (.inr (.hide k, w)) (.inl X) a b = false) :
    parsedHideOp L D R w 0 h a * parsedPauliXOp L D R b = 0 := by
  rw [← (parsedPauliX_hide_commute L D R w h b a).eq]
  exact parsedPauliX_hide_reject_zero L D R X Z DP w k hk h b a
    (by rwa [check_pauli_aux_swap L D X Z DP])

theorem parsedSample_pauliZ_reject_zero {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (a b : ParsedAnswer (ι → F) A (ι → F))
    (hr : TypedPredicate.check L X Z id D DP (.inr (.sample, w)) (.inl Z) a b = false) :
    parsedCoreOp L D R (true, w) a * parsedPauliZOp L D R b = 0 := by
  rw [← (parsedPauliZ_sample_commute L D R w b a).eq]
  exact parsedPauliZ_sample_reject_zero L D R X Z DP w b a
    (by rwa [check_pauli_aux_swap L D X Z DP])

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.ParsedPauliTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Changing only the Pauli payload in a parsed answer

The map may depend on the question label. Auxiliary registers and source
answers are unchanged. Endpoint-local projection agreements suffice for all
mixed checks, and equality consistency survives every deterministic map.
-/

noncomputable section
namespace MIPRE.Introspection
open Classical
set_option backward.isDefEq.respectTransparency false

namespace ParsedAnswer
variable {V A P B T : Type*} {ℓ : ℕ}

def mapPauli (f : QuestionType T ℓ → P → B) (t : QuestionType T ℓ) :
    ParsedAnswer V A P → ParsedAnswer V A B
  | .pauli a => .pauli (f t a)
  | .pair y a => .pair y a
  | .read y yp a => .read y yp a
  | .hide y yp x => .hide y yp x

@[simp] theorem fits_mapPauli {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (f : QuestionType T ℓ → P → B) (t : QuestionType T ℓ)
    (a : ParsedAnswer (ι → F) A P) :
    TypedPredicate.fits t (mapPauli f t a) = TypedPredicate.fits t a := by
  rcases t with p | ⟨u,w⟩
  · cases a <;> rfl
  · cases u <;> cases a <;> rfl

end ParsedAnswer

namespace AuxiliaryQuotient
variable {F ι A PA PB P : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (X Z : P)
  (π : PA → ι → F) (π' : PB → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (f : QuestionType P ℓ → PA → PB)

/-- Only the distinguished Pauli endpoints require projection compatibility. -/
theorem directed_mapPauli (t u : QuestionType P ℓ)
    (a b : ParsedAnswer (ι → F) A PA)
    (hp : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      π' (f (.inl p) c) = π c)
    (h : directed L X Z π D t u a b = true) :
    directed L X Z π' D t u (ParsedAnswer.mapPauli f t a)
      (ParsedAnswer.mapPauli f u b) = true := by
  fun_cases directed L X Z π D t u a b
  all_goals try simp_all only [ParsedAnswer.mapPauli, directed, ↓reduceIte]
  case case1 w a z b =>
    simpa only [ParsedAnswer.mapPauli, directed, ↓reduceIte,
      hp Z a (Or.inr rfl) rfl rfl] using h
  case case11 p k w a y yp x hw =>
    simpa only [hp X a (Or.inl rfl) rfl rfl] using h
  case case14 =>
    split <;> try rfl
    all_goals cases a <;> cases b <;> simp_all [-Bool.forall_bool]
    all_goals
      rename_i hbad
      exfalso
      apply hbad <;> rfl

/-- A type-dependent Pauli encoding or decoding preserves accepted tuples. -/
theorem check_mapPauli
    (DP : P → P → PA → PA → Bool) (DP' : P → P → PB → PB → Bool)
    (t u : QuestionType P ℓ) (a b : ParsedAnswer (ι → F) A PA)
    (hpa : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      π' (f (.inl p) c) = π c)
    (hpb : ∀ p c, (p = X ∨ p = Z) → u = .inl p → b = .pauli c →
      π' (f (.inl p) c) = π c)
    (hDP : ∀ p q x y, t = .inl p → u = .inl q → a = .pauli x → b = .pauli y →
      DP p q x y = true → DP' p q (f (.inl p) x) (f (.inl q) y) = true)
    (h : check L X Z π D DP t u a b = true) :
    check L X Z π' D DP' t u (ParsedAnswer.mapPauli f t a)
      (ParsedAnswer.mapPauli f u b) = true := by
  have hd := directed_mapPauli L X Z π π' D f t u a b hpa
  have hr := directed_mapPauli L X Z π π' D f u t b a hpb
  simp only [check, Bool.and_eq_true, ParsedAnswer.fits_mapPauli] at h ⊢
  refine ⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,?_⟩,?_⟩,hd h.1.2⟩,hr h.2⟩
  · by_cases htu : t = u
    · subst u
      have hab : a = b := of_decide_eq_true (by simpa only [↓reduceIte] using h.1.1.1.2)
      subst b
      simp
    · simp [htu]
  · rcases t with p | ⟨t,w⟩ <;> rcases u with q | ⟨u,v⟩ <;>
      cases a <;> cases b <;> try rfl
    exact hDP p q _ _ rfl rfl rfl rfl h.1.1.2

end AuxiliaryQuotient

namespace ParsedAnswer
variable {V A B PA P : Type*} {ℓ : ℕ}

/-- Map the original answer in the pair and Read formats. -/
def mapAnswer (g : A → B) : ParsedAnswer V A PA → ParsedAnswer V B PA
  | .pauli a => .pauli a
  | .pair y a => .pair y (g a)
  | .read y yp a => .read y yp (g a)
  | .hide y yp x => .hide y yp x

@[simp] theorem fits_mapAnswer {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (g : A → B) (t : QuestionType P ℓ) (a : ParsedAnswer (ι → F) A PA) :
    TypedPredicate.fits t (mapAnswer g a) = TypedPredicate.fits t a := by
  rcases t with p | ⟨u,w⟩
  · cases a <;> rfl
  · cases u <;> cases a <;> rfl

end ParsedAnswer

namespace AuxiliaryQuotient
variable {F ι A B PA P : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (X Z : P) (π : PA → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (D' : (ι → F) → (ι → F) → B → B → Bool) (g : A → B)

/-- Source-predicate compatibility is required only for the actual endpoint payloads. -/
theorem directed_mapAnswer (t u : QuestionType P ℓ)
    (a b : ParsedAnswer (ι → F) A PA)
    (hD : ∀ x y c d, a = .pair x c → b = .pair y d →
      D x y c d = true → D' x y (g c) (g d) = true)
    (h : directed L X Z π D t u a b = true) :
    directed L X Z π D' t u (ParsedAnswer.mapAnswer g a)
      (ParsedAnswer.mapAnswer g b) = true := by
  fun_cases directed L X Z π D t u a b
  all_goals try (solve
    | simpa only [ParsedAnswer.mapAnswer, directed, CLChecks.hidingRead] using h
    | simp_all only [ParsedAnswer.mapAnswer, directed, CLChecks.hidingRead, ↓reduceIte])
  case case3 w y a z b =>
    have he : y = (L w).eval z ∧ a = b := by
      simpa [directed, CLChecks.sampling] using h
    simp [ParsedAnswer.mapAnswer, directed, CLChecks.sampling, he.1, he.2]
  case case5 w y a z zp b =>
    have he : y = z ∧ a = b := by simpa [directed, CLChecks.reading] using h
    simp [ParsedAnswer.mapAnswer, directed, CLChecks.reading, he.1, he.2]
  case case14 =>
    simp only [ParsedAnswer.mapAnswer, directed]
    split <;> try rfl
    all_goals cases a <;> cases b <;> simp_all [-Bool.forall_bool]
    all_goals
      rename_i hbad
      exfalso
      apply hbad <;> rfl

/-- In particular, bounded decoding of source answers preserves all accepted checks. -/
theorem check_mapAnswer (DP : P → P → PA → PA → Bool)
    (t u : QuestionType P ℓ) (a b : ParsedAnswer (ι → F) A PA)
    (hD : ∀ x y c d, a = .pair x c → b = .pair y d →
      D x y c d = true → D' x y (g c) (g d) = true)
    (hDr : ∀ x y c d, b = .pair x c → a = .pair y d →
      D x y c d = true → D' x y (g c) (g d) = true)
    (h : check L X Z π D DP t u a b = true) :
    check L X Z π D' DP t u (ParsedAnswer.mapAnswer g a)
      (ParsedAnswer.mapAnswer g b) = true := by
  have hd := directed_mapAnswer L X Z π D D' g t u a b hD
  have hr := directed_mapAnswer L X Z π D D' g u t b a hDr
  simp only [check, Bool.and_eq_true, ParsedAnswer.fits_mapAnswer] at h ⊢
  refine ⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,?_⟩,?_⟩,hd h.1.2⟩,hr h.2⟩
  · by_cases htu : t = u
    · subst u
      have hab : a = b := of_decide_eq_true (by simpa only [↓reduceIte] using h.1.1.1.2)
      subst b
      simp
    · simp [htu]
  · rcases t with p | ⟨t,w⟩ <;> rcases u with q | ⟨u,v⟩ <;>
      cases a <;> cases b <;> exact h.1.1.2

end AuxiliaryQuotient
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.BoundedAnswerCoding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Finite original-answer payloads for the compiled introspection game -/

namespace MIPRE.Introspection.AuxiliaryAnswer
open Cost
variable {P PA V : Type*} {Q ℓ : ℕ}

/-- A total decoder into the finite verifier alphabet. The format check makes
the default branch irrelevant on every accepted pair or Read endpoint. -/
def bounded (R : ℕ) (bs : BitStr) : Verifier.Answers R :=
  if h : bs.length ≤ R then ⟨bs,h⟩ else ⟨[],by simp⟩

@[simp] theorem bounded_val {R : ℕ} (bs : BitStr) (h : bs.length ≤ R) :
    (bounded R bs).val = bs := by simp [bounded, h]

@[simp] theorem bounded_subtype (R : ℕ) (a : Verifier.Answers R) :
    bounded R a.val = a := Subtype.ext (bounded_val _ a.property)

/-- The internal bound applies exactly to payloads carrying an original answer. -/
def payloadBound (R : ℕ) : ParsedAnswer V BitStr PA → Prop
  | .pair _ a | .read _ _ a => a.length ≤ R
  | _ => True

theorem payloadBound_decode (R : ℕ) (t : QuestionType P ℓ) (bs : BitStr)
    (h : Valid Q R t bs) : payloadBound R (decode Q t bs) := by
  rcases t with p | ⟨t,w⟩
  · trivial
  · cases t with
    | introspect | sample => exact h.2.2
    | read => exact h.2.2.2
    | hide k => trivial

/-- Every accepted auxiliary payload already contains one full register. -/
theorem valid_aux_length (R : ℕ) (t : AuxType ℓ) (w : Bool) (bs : BitStr)
    (h : Valid Q R (.inr (t,w) : QuestionType P ℓ) bs) : Q ≤ bs.length := by
  cases t with
  | introspect | sample =>
    rw [h.1, AnswerParser.pairBits_length]
    have hw := h.2.1
    omega
  | read | hide k =>
    rw [h.1, AnswerParser.tripleBits_length]
    have hw := h.2.1
    omega

end MIPRE.Introspection.AuxiliaryAnswer

end


