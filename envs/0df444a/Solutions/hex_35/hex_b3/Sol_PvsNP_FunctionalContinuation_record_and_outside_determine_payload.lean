-- Prove2me | solution 1 for PvsNP.FunctionalContinuation.record_and_outside_determine_payload
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T14:20:44.222181+00:00
-- url     : https://prove2.me/submissions/1fdd40ae-a8b8-4767-9552-e6fea2118857

import Mathlib

set_option autoImplicit false

namespace FunctionalContinuationAux

variable {Label Index Record : Type} [DecidableEq Label] {bits : ℕ}

abbrev Payload (Label : Type) (bits : ℕ) := Label → Fin bits → Bool

def mask (labels : Finset Label) (payload : Payload Label bits) : Payload Label bits :=
  fun label column => if label ∈ labels then false else payload label column

def emit (label : Index → Label) (column : Index → Fin bits)
    (payload : Payload Label bits) : Index → Bool :=
  fun i => payload (label i) (column i)

def patch (owned : Index → Bool) (label : Index → Label) (column : Index → Fin bits)
    (source donor : Payload Label bits) : Index → Bool :=
  fun i => if owned i then emit label column donor i else emit label column source i

/-- In an exact verifier with a unique suffix for each diagnostic prefix,
a single-window replay has no freedom on any observable omitted coordinate.
Consequently the record and the unmasked payload determine the entire
payload, even when the omitted coordinates depend on the record. -/
theorem record_and_outside_injective
    (record : Payload Label bits → Record) (omitted : Record → Finset Label)
    (owned : Record → Index → Bool) (label : Index → Label) (column : Index → Fin bits)
    (accepted : Payload Label bits → (Index → Bool) → Prop)
    (unique : ∀ source suffix, accepted source suffix → suffix = emit label column source)
    (visible : ∀ r p, p ∈ omitted r → ∀ c, ∃ i,
      owned r i = true ∧ label i = p ∧ column i = c)
    (replay : ∀ source donor, record source = record donor →
      mask (omitted (record source)) source = mask (omitted (record donor)) donor →
      accepted source (patch (owned (record source)) label column source donor)) :
    Function.Injective (fun payload => (record payload, mask (omitted (record payload)) payload)) := by
  intro source donor key
  have sameRecord : record source = record donor := congrArg Prod.fst key
  have sameOutside : mask (omitted (record source)) source =
      mask (omitted (record donor)) donor := congrArg Prod.snd key
  have clean := unique source _ (replay source donor sameRecord sameOutside)
  funext p c
  by_cases inside : p ∈ omitted (record source)
  · obtain ⟨i, ownedHere, labelHere, columnHere⟩ := visible _ p inside c
    have sameAt := congrFun clean i
    simpa only [patch, ownedHere, if_true, emit, labelHere, columnHere] using sameAt.symm
  · have notDonor : p ∉ omitted (record donor) := by rwa [← sameRecord]
    have sameAt := congrFun (congrFun sameOutside p) c
    simpa only [mask, if_neg inside, if_neg notDonor] using sameAt

end FunctionalContinuationAux

theorem solution {Label Index Record : Type} [DecidableEq Label] {bits : ℕ}
    (record : (Label → Fin bits → Bool) → Record)
    (omitted : Record → Finset Label) (owned : Record → Index → Bool)
    (label : Index → Label) (column : Index → Fin bits)
    (accepted : (Label → Fin bits → Bool) → (Index → Bool) → Prop)
    (unique : ∀ source suffix, accepted source suffix →
      suffix = fun i => source (label i) (column i))
    (visible : ∀ r p, p ∈ omitted r → ∀ c, ∃ i,
      owned r i = true ∧ label i = p ∧ column i = c)
    (replay : ∀ source donor, record source = record donor →
      (fun p c => if p ∈ omitted (record source) then false else source p c) =
        (fun p c => if p ∈ omitted (record donor) then false else donor p c) →
      accepted source (fun i =>
        if owned (record source) i then donor (label i) (column i)
        else source (label i) (column i))) :
    Function.Injective (fun payload => (record payload,
      fun p c => if p ∈ omitted (record payload) then false else payload p c)) :=
  FunctionalContinuationAux.record_and_outside_injective record omitted owned label column
    accepted unique visible replay
