-- Prove2me | solution 1 for PvsNP.finite_partial_cell_claims_follow_the_local_evolution
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:57.857716+00:00
-- url     : https://prove2.me/submissions/9cec95ba-9710-4fb8-a746-f2e598778e16

import Mathlib

set_option autoImplicit false

namespace PvsNP.ObservationalSlice

/-- A time-dependent local evolution. Only the listed parent locations
are passed to the update function. -/
def rows {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (start : Position → Symbol) : ℕ → Position → Symbol
  | 0 => start
  | t + 1 => fun a => rule t a (fun k => rows parents rule start t (parents t a k))

/-- Any asserted value is forced by previously asserted parents.
Unasserted cells can be completed independently for this check. -/
theorem partial_claim_sound {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (start : Position → Symbol) (claim : ℕ → Position → Option Symbol)
    (base : ∀ a s, claim 0 a = some s → start a = s)
    (localCheck : ∀ t a s, claim (t + 1) a = some s →
      ∀ word : Slot → Symbol,
        (∀ k v, claim t (parents t a k) = some v → word k = v) →
        rule t a word = s) :
    ∀ t a s, claim t a = some s → rows parents rule start t a = s := by
  intro t
  induction t with
  | zero => exact base
  | succ t ih =>
      intro a s found
      exact localCheck t a s found (fun k => rows parents rule start t (parents t a k))
        (fun k v hv => ih (parents t a k) v hv)

theorem finite_claim_sound {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (actual : ℕ → Position → Symbol) (claim : ℕ → Position → Option Symbol) (limit : ℕ)
    (step : ∀ t a, actual (t + 1) a = rule t a (fun k => actual t (parents t a k)))
    (base : ∀ a s, claim 0 a = some s → actual 0 a = s)
    (localCheck : ∀ t < limit, ∀ a s, claim (t + 1) a = some s →
      ∀ word : Slot → Symbol,
        (∀ k v, claim t (parents t a k) = some v → word k = v) →
        rule t a word = s) :
    ∀ t ≤ limit, ∀ a s, claim t a = some s → actual t a = s := by
  intro t
  induction t with
  | zero => exact fun _ => base
  | succ t ih =>
      intro within a s found
      rw [step]
      exact localCheck t (Nat.lt_of_succ_le within) a s found _
        (fun k v hv => ih (Nat.le_of_succ_le within) _ v hv)

/-- Set-valued and singleton assertions use the same induction. -/
theorem allowed_cells_sound {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (start : Position → Symbol) (allowed : ℕ → Position → Set Symbol)
    (base : ∀ a, start a ∈ allowed 0 a)
    (localCheck : ∀ t a (word : Slot → Symbol),
      (∀ k, word k ∈ allowed t (parents t a k)) →
        rule t a word ∈ allowed (t + 1) a) :
    ∀ t a, rows parents rule start t a ∈ allowed t a := by
  intro t
  induction t with
  | zero => exact base
  | succ t ih =>
      intro a
      exact localCheck t a (fun k => rows parents rule start t (parents t a k))
        (fun k => ih (parents t a k))

/-- The strongest closed per-cell abstraction is obtained by taking
all outputs of Cartesian products of the previous sets. -/
def envelope {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (start : Position → Set Symbol) : ℕ → Position → Set Symbol
  | 0 => start
  | t + 1 => fun a => {s | ∃ word : Slot → Symbol,
      (∀ k, word k ∈ envelope parents rule start t (parents t a k)) ∧ rule t a word = s}

theorem envelope_least {Position Symbol Slot : Type*}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (start : Position → Set Symbol) (certificate : ℕ → Position → Set Symbol)
    (base : ∀ a, start a ⊆ certificate 0 a)
    (closed : ∀ t a (word : Slot → Symbol), (∀ k, word k ∈ certificate t (parents t a k)) →
      rule t a word ∈ certificate (t + 1) a) :
    ∀ t a, envelope parents rule start t a ⊆ certificate t a := by
  intro t
  induction t with
  | zero => exact base
  | succ t ih =>
      intro a s hs
      obtain ⟨word, hs, rfl⟩ := hs
      exact closed t a word (fun k => ih _ (hs k))

/-- For a monotone rule, its two extremal completions give exactly the
constant-value local consequence test on an interval of inputs. -/
theorem monotone_local_extremes {Input Output : Type*} [Preorder Input] [PartialOrder Output]
    (rule : Input → Output) (mono : Monotone rule) (lo hi : Input)
    (ordered : lo ≤ hi) (wanted : Output) :
    (∀ x, lo ≤ x → x ≤ hi → rule x = wanted) ↔ rule lo = wanted ∧ rule hi = wanted := by
  constructor
  · intro all
    exact ⟨all lo le_rfl ordered, all hi ordered le_rfl⟩
  · rintro ⟨lower, upper⟩ x hl hu
    exact le_antisymm (upper ▸ mono hu) (lower ▸ mono hl)

end PvsNP.ObservationalSlice

theorem solution {Position Symbol Slot : Type}
    (parents : ℕ → Position → Slot → Position)
    (rule : ℕ → Position → (Slot → Symbol) → Symbol)
    (actual : ℕ → Position → Symbol) (claim : ℕ → Position → Option Symbol) (limit : ℕ)
    (step : ∀ t a, actual (t + 1) a = rule t a (fun k => actual t (parents t a k)))
    (base : ∀ a s, claim 0 a = some s → actual 0 a = s)
    (localCheck : ∀ t < limit, ∀ a s, claim (t + 1) a = some s →
      ∀ word : Slot → Symbol,
        (∀ k v, claim t (parents t a k) = some v → word k = v) →
        rule t a word = s) :
    ∀ t ≤ limit, ∀ a s, claim t a = some s → actual t a = s := by
  exact PvsNP.ObservationalSlice.finite_claim_sound parents rule actual claim limit step base localCheck
