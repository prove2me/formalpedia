-- Prove2me | Definitions.hex_a1.hex_cb.Def_OpenAddr
-- name    : OpenAddr
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T23:25:32.639908+00:00
-- url     : https://prove2.me/theorems/a1cb038f-3f4a-5bc6-8d8a-1c7ea67bf37a
-- title:
--   Open addressing without reordering
-- statement:
--   # Open addressing without reordering
--
--   Model of Farach-Colton, Krapivin, Kuszmaul, "Optimal Bounds for Open Addressing Without
--   Reordering" (FOCS 2024, arXiv 2501.02305), §1 and §5.1.
--
--   An array has `n` slots. Keys `k₀, k₁, …` are inserted one at a time and are never moved
--   afterwards (no reordering). Each key gets a *probe sequence* `h : Fin H → Fin n`, drawn
--   independently for every key from a fixed distribution `P` chosen by the scheme (fully random
--   hashing; as in §5.1 the probe sequences of distinct keys are i.i.d.). The insertion rule `A`
--   chooses the index `i = A past h` and the key is stored in slot `h i`, which must be empty.
--   `A` may depend on the probe sequences of all previous keys (hence on the current occupancy)
--   and on all of `h`. If the key is stored at index `i`, its *probe complexity* is `i + 1`
--   (a query finds it with `i + 1` probes `h 0, …, h i`).
--
--   Probe sequences have a finite length `H` (a parameter chosen by the scheme). A scheme is
--   `Valid` for `m` insertions if it always stores the key in an empty slot; this forces every
--   sequence in the support of `P` to reach an empty slot, e.g. by ending with an enumeration of
--   all slots, so finite `H` is no restriction for upper bounds up to an additive cost that the
--   explicit constants absorb, and the lower bound holds for every `H`.
--
--   A scheme is *greedy* if every key uses the first empty slot of its probe sequence.
--
--   Load factor `1 - δ` with `δ = 2⁻ᵃ`: the number of insertions is `n - ⌊n / 2ᵃ⌋`.
-- source:
--   Farach-Colton–Krapivin–Kuszmaul, FOCS 2024, https://arxiv.org/abs/2501.02305

import Mathlib

/-!
# Open addressing without reordering

Model of Farach-Colton, Krapivin, Kuszmaul, "Optimal Bounds for Open Addressing Without
Reordering" (FOCS 2024, arXiv 2501.02305), §1 and §5.1.

An array has `n` slots. Keys `k₀, k₁, …` are inserted one at a time and are never moved
afterwards (no reordering). Each key gets a *probe sequence* `h : Fin H → Fin n`, drawn
independently for every key from a fixed distribution `P` chosen by the scheme (fully random
hashing; as in §5.1 the probe sequences of distinct keys are i.i.d.). The insertion rule `A`
chooses the index `i = A past h` and the key is stored in slot `h i`, which must be empty.
`A` may depend on the probe sequences of all previous keys (hence on the current occupancy)
and on all of `h`. If the key is stored at index `i`, its *probe complexity* is `i + 1`
(a query finds it with `i + 1` probes `h 0, …, h i`).

Probe sequences have a finite length `H` (a parameter chosen by the scheme). A scheme is
`Valid` for `m` insertions if it always stores the key in an empty slot; this forces every
sequence in the support of `P` to reach an empty slot, e.g. by ending with an enumeration of
all slots, so finite `H` is no restriction for upper bounds up to an additive cost that the
explicit constants absorb, and the lower bound holds for every `H`.

A scheme is *greedy* if every key uses the first empty slot of its probe sequence.

Load factor `1 - δ` with `δ = 2⁻ᵃ`: the number of insertions is `n - ⌊n / 2ᵃ⌋`.
-/

open Finset

namespace OpenAddr

/-- A probe sequence of length `H` into `n` slots. -/
abbrev Seq (n H : ℕ) := Fin H → Fin n

/-- An open-addressing scheme without reordering: the probe-sequence distribution and the
insertion rule. -/
structure Scheme (n H : ℕ) where
  /-- Distribution of each key's probe sequence (i.i.d. across keys). -/
  P : PMF (Seq n H)
  /-- Index used by the new key, given the previous keys' probe sequences (in insertion
  order) and the new key's probe sequence. -/
  A : List (Seq n H) → Seq n H → Fin H

namespace Scheme
variable {n H : ℕ}

/-- The slot used by a new key with probe sequence `h` after the keys `past`. -/
def slot (S : Scheme n H) (past : List (Seq n H)) (h : Seq n H) : Fin n :=
  h (S.A past h)

/-- The occupied slots after inserting the keys of `hist` in order. -/
def occupied (S : Scheme n H) (hist : List (Seq n H)) : Finset (Fin n) :=
  (Finset.range hist.length).attach.image fun t =>
    S.slot (hist.take t.1) (hist[t.1]'(Finset.mem_range.mp t.2))

/-- The scheme never stores a key in an occupied slot during the first `m` insertions,
for all probe sequences in the support of `P`. -/
def Valid (S : Scheme n H) (m : ℕ) : Prop :=
  ∀ past : List (Seq n H), past.length < m → (∀ g ∈ past, S.P g ≠ 0) →
    ∀ h : Seq n H, S.P h ≠ 0 → S.slot past h ∉ S.occupied past

/-- Greedy: every key uses the first empty slot of its probe sequence. -/
def Greedy (S : Scheme n H) : Prop :=
  ∀ (past : List (Seq n H)) (h : Seq n H) (i : Fin H), i < S.A past h →
    h i ∈ S.occupied past

/-- Expected probe complexity of the key inserted at time `t` (0-based): the expectation of
`A(h₀, …, h_{t-1}; h_t) + 1` over i.i.d. `h₀, …, h_t ∼ P`. -/
noncomputable def expY (S : Scheme n H) (t : ℕ) : ℝ :=
  ∑ hs : Fin (t + 1) → Seq n H, (∏ i, (S.P (hs i)).toReal) *
    (((S.A (List.ofFn fun i : Fin t => hs i.castSucc) (hs (Fin.last t))).val + 1 : ℕ) : ℝ)

end Scheme

/-- Number of insertions at load factor `1 - 2⁻ᵃ`: `n - ⌊n / 2ᵃ⌋`. -/
def numIns (n a : ℕ) : ℕ := n - n / 2 ^ a

end OpenAddr


