-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a383245
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:22.549905+00:00
-- url     : https://prove2.me/submissions/5e5c7324-0b0d-43ca-b34f-07f0a48e7aac

import Mathlib
import Definitions.hex_23.hex_b3.Def_Sublemma_Rem_oeis_a383245

set_option autoImplicit false

open Problem

/-!
# Repunits connect every two terms

A repunit starts with one, so it may follow every term with a
nonzero last digit. It ends with one, so it can precede every
admissible term. Fresh repunits keep the recursion defined, and
omitting any repunit would bound the injective sequence. A repunit
chosen sufficiently late then forces any omitted admissible value to
bound a later choice, contradicting finiteness of the smaller choices.
-/

namespace OMA.A383245

open Problem

/-- A repunit of length k + 1. -/
private def repunit (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (k + 1) 1)

/-- The decimal digit list of a repunit is precisely its string of ones. -/
private lemma repunit_digits (k : ℕ) :
    Nat.digits 10 (repunit k) = List.replicate (k + 1) 1 := by
  apply Nat.digits_ofDigits 10 (by decide) <;> simp +contextual

/-- Repunits with different lengths are distinct. -/
private lemma infinite_repunits : (Set.range repunit).Infinite :=
  Set.infinite_range_of_injective fun i j h => by
    simpa [repunit_digits] using congrArg (fun x => (Nat.digits 10 x).length) h

/-- All digits of a repunit are odd, so its internal steps are allowed. -/
private lemma repunit_admissible (k : ℕ) : admissible (repunit k) := by
  refine ⟨Nat.pos_of_ne_zero fun h => by simpa [h] using repunit_digits k, by simp [repunit_digits], ?_⟩
  rw [repunit_digits, List.reverse_replicate]
  exact List.isChain_replicate_of_rel _ fun h => absurd h (by decide)

/-- An admissible value has a nonzero last digit. -/
private lemma lastDigit_ne_zero {m : ℕ} (hm : admissible m) : lastDigit m ≠ 0 :=
  fun h => hm.2.1 (by simp_all [lastDigit, Nat.digits_def' (by decide : 1 < 10) hm.1])

/-- A repunit may follow any number with a nonzero last digit. -/
private lemma before_repunit (previous k : ℕ) (hp : lastDigit previous ≠ 0) :
    follows previous (repunit k) := by
  simp [follows, firstDigit, repunit_digits, List.head?_replicate, digitStep]; omega

/-- A repunit ends in one, so it may precede any number. -/
private lemma after_repunit (k m : ℕ) : follows (repunit k) m := by
  simp [follows, lastDigit, repunit_digits, List.replicate_succ, digitStep]

/-- The state records the new choice and inserts it among the used values. -/
private lemma state_step (n : ℕ) : state (n + 1) = (insert (a n) (state n).1, a n) := rfl

/-- A fresh repunit is a candidate whenever the previous digit is nonzero. -/
private lemma next_spec (used : Finset ℕ) (previous : ℕ) (hp : lastDigit previous ≠ 0) :
    admissible (next used previous) ∧ next used previous ∉ used ∧
      follows previous (next used previous) := by
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := infinite_repunits.exists_notMem_finset used
  exact Nat.sInf_mem (s := {v | admissible v ∧ v ∉ used ∧ follows previous v})
    ⟨repunit k, repunit_admissible k, hfresh, before_repunit _ k hp⟩

/-- The seed ends in one and all subsequent last digits come from admissible values. -/
private lemma state_last_ne_zero (n : ℕ) : lastDigit (state n).2 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state_step]
    exact lastDigit_ne_zero (next_spec _ _ ih).1

/-- Each step produces an admissible fresh value satisfying the boundary rule. -/
private lemma step_spec (n : ℕ) :
    admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) :=
  next_spec _ _ (state_last_ne_zero n)

/-- A candidate bounds the least choice from above. -/
private lemma step_le (n m : ℕ) (hm : admissible m) (hfresh : m ∉ (state n).1)
    (hfollow : follows (state n).2 m) : a n ≤ m :=
  Nat.sInf_le (s := {v | admissible v ∧ v ∉ (state n).1 ∧ follows (state n).2 v})
    ⟨hm, hfresh, hfollow⟩

/-- Every entry persists in all later states. -/
private lemma used_mono : Monotone (fun n => (state n).1) :=
  monotone_nat_of_le_succ fun n => Finset.subset_insert (a n) _

/-- A just-chosen value is in the next state. -/
private lemma used_next (n : ℕ) : a n ∈ (state (n + 1)).1 := Finset.mem_insert_self _ _

/-- Any used value is an output of the sequence. -/
private lemma used_occurs {m : ℕ} (n : ℕ) (hm : m ∈ (state n).1) : ∃ i, a i = m := by
  induction n with
  | zero => simp [state] at hm
  | succ n ih =>
    rw [state_step, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact ⟨n, h.symm⟩
    · exact ih h

/-- A later choice cannot equal an earlier one. -/
private lemma injective_a : Function.Injective a :=
  .of_lt_imp_ne fun i j hij h => (step_spec j).2.1 (h ▸ used_mono hij (used_next i))

/-- Skipping an always-eligible repunit would bound every output. -/
private lemma repunit_occurs (k : ℕ) : ∃ i, a i = repunit k := by
  by_contra h
  have hbound : Set.range a ⊆ Set.Iic (repunit k) := by
    rintro _ ⟨n, rfl⟩
    exact step_le n _ (repunit_admissible k) (fun hf => h (used_occurs n hf)) (before_repunit _ k (state_last_ne_zero n))
  exact (Set.infinite_range_of_injective injective_a) ((Set.finite_Iic _).subset hbound)

/-- A late repunit forces a choice no larger than an omitted admissible value. -/
private lemma admissible_occurs (m : ℕ) (hm : admissible m) : ∃ i, a i = m := by
  by_contra h
  have hfinite : {i | a i ≤ m}.Finite :=
    (Set.finite_Iic m).preimage injective_a.injOn
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := infinite_repunits.exists_notMem_finset (state (N + 1)).1
  obtain ⟨i, hi⟩ := repunit_occurs k
  have hiN : N < i := by
    by_contra! hle
    apply hfresh
    rw [← hi]
    exact used_mono (Nat.succ_le_succ hle) (used_next i)
  have hlast : (state (i + 1)).2 = repunit k := by rw [state_step]; exact hi
  have hle : a (i + 1) ≤ m :=
    step_le (i + 1) m hm (fun hf => h (used_occurs (i + 1) hf)) (hlast.symm ▸ after_repunit k m)
  have hindex : i + 1 ≤ N := hN hle
  omega

end OMA.A383245

open Problem in
theorem solution : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  have key : ∀ m : ℕ, (∃ n : ℕ, a n = m) ↔ admissible m := fun m =>
    ⟨by rintro ⟨n, rfl⟩; exact (OMA.A383245.step_spec n).1, OMA.A383245.admissible_occurs m⟩
  intro m
  rw [key]
  simp only [admissible, inEntry]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  simp only [hm, hm.ne', true_and, false_or, List.isChain_iff_forall_rel_of_append_cons_cons,
    digitStep]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨h'.1, fun d e s t eq hd => h'.2 d e ⟨s, t, by simp [eq]⟩ hd⟩
  · rintro (h0 | ⟨d, e, ⟨s, t, hst⟩, hd, hde⟩) ⟨h0', hc⟩
    · exact h0' h0
    · have := hc (a := d) (b := e) (l₁ := s) (l₂ := t) (by rw [← hst]; simp) hd
      omega
