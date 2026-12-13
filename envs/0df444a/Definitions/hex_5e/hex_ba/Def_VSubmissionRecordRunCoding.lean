-- Prove2me | Definitions.hex_5e.hex_ba.Def_VSubmissionRecordRunCoding
-- name    : VSubmissionRecordRunCoding
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:28:44.599909+00:00
-- url     : https://prove2.me/theorems/5eba62a0-6a72-58ac-b9cc-92ce32add2e7
-- title:
--   Van der Waerden module Submission.Record.RunCoding
-- statement:
--   Module `Submission.Record.RunCoding` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

open scoped BigOperators

namespace OAI.QuantitativeVanDerWaerden

/-- A residue and two endpoints describe all occurrences of one nonempty run. -/
structure RunCode (h k : ℕ) where
  residue : Fin h
  first : Fin k
  last : Fin k
  deriving DecidableEq

namespace RunCode

def Contains {h k : ℕ} (R : RunCode h k) (j : Fin k) : Prop :=
  j.val % h = R.residue.val ∧ R.first ≤ j ∧ j ≤ R.last

instance (h k : ℕ) : Fintype (RunCode h k) :=
  Fintype.ofEquiv (Fin h × Fin k × Fin k)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun R => (R.residue, R.first, R.last)
      left_inv := by intro t; cases t; rfl
      right_inv := by intro R; cases R; rfl }

theorem card (h k : ℕ) : Fintype.card (RunCode h k) = h * (k * k) := by
  let e : RunCode h k ≃ (Fin h × Fin k × Fin k) :=
    { toFun := fun R => (R.residue, R.first, R.last)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := by intro R; cases R; rfl
      right_inv := by intro t; cases t; rfl }
  rw [Fintype.card_congr e]
  simp

end RunCode

/-- If a fiber is confined to a residue and is order-convex there, its
first and last occurrences give an exact (not approximate) descriptor. -/
theorem exists_runCode {L : Type*} [DecidableEq L] {h k : ℕ} (hh : 0 < h)
    (word : Fin k → L) (β : L) (hne : ∃ i, word i = β)
    (hres : ∀ i j, word i = β → word j = β → i.val % h = j.val % h)
    (hconv : ∀ i j l, i ≤ j → j ≤ l → i.val % h = j.val % h →
      word i = β → word l = β → word j = β) :
    ∃ R : RunCode h k, ∀ i, word i = β ↔ R.Contains i := by
  let s := Finset.univ.filter fun i => word i = β
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let f := s.min' hs
  let l := s.max' hs
  have hf : word f = β := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hl : word l = β := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  refine ⟨⟨⟨f.val % h, Nat.mod_lt _ hh⟩, f, l⟩, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact ⟨hres i f hi hf, s.min'_le i his, s.le_max' i his⟩
  · rintro ⟨hi, hfi, hil⟩
    exact hconv f i l hfi hil hi.symm hf hl

/-- Fixed-width encoding by padding with an unused symbol. Each used slot
records only a residue, first and last position, and the run's color. -/
abbrev ColoredRunDescriptions (h k M : ℕ) := Fin M → Option (RunCode h k × Bool)

theorem coloredRunDescriptions_card (h k M : ℕ) :
    Fintype.card (ColoredRunDescriptions h k M) = (2 * h * k * k + 1) ^ M := by
  rw [Fintype.card_pi_const, Fintype.card_option, Fintype.card_prod, RunCode.card,
    Fintype.card_bool]
  congr 1
  ring

/-- Number of non-light labels, using exact rational-style cross
multiplication instead of rounding `k/M`. -/
theorem heavy_label_card_le {L : Type*} [DecidableEq L] {k : ℕ} (word : Fin k → L)
    (s : Finset L) (M : ℕ)
    (hheavy : ∀ b ∈ s, k < M * (Finset.univ.filter fun j => word j = b).card) :
    s.card ≤ M := by
  classical
  by_cases hs : s.Nonempty
  · have hfib : ∑ b ∈ s, (Finset.univ.filter fun j => word j = b).card ≤ k := by
      rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := s) (g := word)]
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin k)))
        (p := fun j => word j ∈ s)
    have hsum := Finset.sum_lt_sum_of_nonempty hs hheavy
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hle := Nat.mul_le_mul_left M hfib
    by_contra! hbad
    exact (not_lt_of_ge (Nat.mul_le_mul_right k hbad.le)) (hsum.trans_le hle)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- With at most two occurrences per label, a set of labels covering `N`
positions must contain at least `N/2` distinct labels. The heavy-label
exception estimate uses this after removing the light positions. -/
theorem covered_labels_card_lower_bound {L : Type*} [DecidableEq L] {k N : ℕ}
    (word : Fin k → L) (s : Finset L)
    (hpositions : N ≤ (Finset.univ.filter fun j : Fin k => word j ∈ s).card)
    (hmult : ∀ b ∈ s, (Finset.univ.filter fun j : Fin k => word j = b).card ≤ 2) :
    N ≤ 2 * s.card := by
  classical
  have hsum :
      (∑ b ∈ s, (Finset.univ.filter fun j : Fin k => word j = b).card) =
        (Finset.univ.filter fun j : Fin k => word j ∈ s).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := s) (g := word)]
  have hupper :
      (∑ b ∈ s, (Finset.univ.filter fun j : Fin k => word j = b).card) ≤ 2 * s.card := by
    calc
      _ ≤ ∑ _b ∈ s, 2 := Finset.sum_le_sum (fun b hb => hmult b hb)
      _ = 2 * s.card := by simp [Nat.mul_comm]
  omega

/-- Decode the positions and colors of the occupied slots; empty slots impose
no constraints. This decoding does not mention the original full labels. -/
def HasRunColor {h k M : ℕ} (d : ColoredRunDescriptions h k M) (i : Fin k) (b : Bool) : Prop :=
  ∃ t : Fin M, ∃ r : RunCode h k, d t = some (r, b) ∧ r.Contains i

/-- Combine the per-label run descriptors into a single padded color code. -/
theorem exists_coloredRunDescriptions {L : Type*} [DecidableEq L] {h k M : ℕ}
    (word : Fin k → L) (color : L → Bool) (s : Finset L) (hM : s.card ≤ M)
    (hrun : ∀ b ∈ s, ∃ r : RunCode h k, ∀ i : Fin k, word i = b ↔ r.Contains i) :
    ∃ d : ColoredRunDescriptions h k M, ∀ (i : Fin k) (b : Bool),
      HasRunColor d i b ↔ word i ∈ s ∧ color (word i) = b := by
  classical
  let e := Fintype.equivFin {a : L // a ∈ s}
  have hc : Fintype.card {a : L // a ∈ s} ≤ M := by simpa only [Fintype.card_coe] using hM
  choose run hrun' using (fun a : {a : L // a ∈ s} => hrun a.val a.property)
  let d : ColoredRunDescriptions h k M := fun t =>
    if ht : t.val < Fintype.card {a : L // a ∈ s} then
      let a := e.symm ⟨t.val, ht⟩
      some (run a, color a.val)
    else none
  refine ⟨d, fun i b => ⟨?_, ?_⟩⟩
  · rintro ⟨t, r, hcode, hi⟩
    unfold d at hcode
    split at hcode
    · simp only [Option.some.injEq, Prod.mk.injEq] at hcode
      obtain ⟨hr, hb⟩ := hcode
      rw [← hr] at hi
      have he := (hrun' _ i).mpr hi
      exact ⟨he ▸ (show (e.symm _).val ∈ s from (e.symm _).property), he.symm ▸ hb⟩
    · contradiction
  · rintro ⟨hi, hb⟩
    let a : {a : L // a ∈ s} := ⟨word i, hi⟩
    let t : Fin M := ⟨(e a).val, (e a).isLt.trans_le hc⟩
    have ht : t.val < Fintype.card {a : L // a ∈ s} := (e a).isLt
    have ha : e.symm ⟨t.val, ht⟩ = a := e.symm_apply_apply a
    refine ⟨t, run a, ?_, (hrun' a i).mp rfl⟩
    simp only [d, dif_pos ht, ha, Option.some.injEq, Prod.mk.injEq, true_and]
    exact hb

end OAI.QuantitativeVanDerWaerden


