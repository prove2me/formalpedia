-- Prove2me | Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
-- name    : KarpovKarabekyan2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T15:41:49.622416+00:00
-- url     : https://prove2.me/theorems/47284c15-be5f-5123-ab2a-dddeb10db68f
-- title:
--   Borda scores, patterns, attainability, index, CH patterns, basic patterns, colourings
-- statement:
--   A ballot on m alternatives is a permutation of Fin m (alternative z in position (σ z)+1). bordaScore sums positions over the n voters. pattern lists the sizes of the score levels by increasing score. Attainable n L: some n-ballot profile on L.sum alternatives has pattern L. listGcd is the gcd of the entries, index L = L.sum / 2^(v_2 gcd). IsCHPattern L: L is the pattern of a three-voter complementary-halves profile on 2h alternatives. IsBasic L: positive even entries, exactly two = 2 mod 4. sumABelow, sumBAbove, sumA, sumB, IsConfiguration (Section 5) and IsValidColouring (Section 4, conditions V1 and V2) for colourings Fin T -> Bool with true = ladder A.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Sections 1 to 5

import Mathlib

/-!
# Definitions for Karpov and Karabekyan (2026), "A Proof of the Kelly–Qi Conjecture on the
Range of Borda's Rule", arXiv:2612.15764

Alternatives are `Fin m`. A linear ballot is a bijection of `Fin m` onto itself: alternative
`z` is placed in position `σ z`, and its Borda score from that ballot is `(σ z).val + 1`, so the
paper's positions `[m] = {1, …, m}` correspond to `Fin m` shifted by one (top position `m`).
A profile of `n` voters is a function `Fin n → Equiv.Perm (Fin m)`.
-/

set_option autoImplicit false

namespace KarpovKarabekyan2026

open Finset

/-- A linear ballot on `m` alternatives: alternative `z` receives position `σ z`. -/
abbrev Ballot (m : ℕ) := Equiv.Perm (Fin m)

/-- A profile of `n` linear ballots on `m` alternatives. -/
abbrev Profile (n m : ℕ) := Fin n → Ballot m

/-- The Borda score of alternative `z`: the sum over voters of its position in `{1, …, m}`. -/
def bordaScore {n m : ℕ} (P : Profile n m) (z : Fin m) : ℕ :=
  ∑ r, ((P r z : ℕ) + 1)

/-- The pattern of a profile: the sizes of the Borda indifference classes (levels), listed
from the lowest Borda score to the highest. -/
def pattern {n m : ℕ} (P : Profile n m) : List ℕ :=
  ((univ.image (bordaScore P)).sort (· ≤ ·)).map
    (fun s => (univ.filter (fun z => bordaScore P z = s)).card)

/-- `L` is attainable with `n` voters: some profile of `n` linear ballots on `m = L.sum`
alternatives has pattern exactly `L`. -/
def Attainable (n : ℕ) (L : List ℕ) : Prop :=
  ∃ P : Profile n L.sum, pattern P = L

/-- The greatest common divisor of the entries of a list (`0` for the empty list). -/
def listGcd (L : List ℕ) : ℕ := L.foldr Nat.gcd 0

/-- The index `I(L)` of a pattern whose entries are all even: with `2^μ` the largest power of
two dividing every entry, `I(L) = Σ m_k / 2^μ`. -/
def index (L : List ℕ) : ℕ := L.sum / 2 ^ padicValNat 2 (listGcd L)

/-- A complementary-halves (CH) pattern: `L` is the pattern of a three-voter profile on
`L.sum = 2h` alternatives such that, for every alternative `z`, Voter 2 places `z` in the top half
(position `> h`) exactly when Voter 3 places it in the bottom half (position `≤ h`). Voters 1, 2, 3
of the paper are `0, 1, 2`, and positions are `(P r z).val + 1 ∈ {1, …, 2h}`. -/
def IsCHPattern (L : List ℕ) : Prop :=
  ∃ h : ℕ, L.sum = 2 * h ∧ ∃ P : Profile 3 L.sum,
    (∀ z, h < (P 1 z : ℕ) + 1 ↔ (P 2 z : ℕ) + 1 ≤ h) ∧ pattern P = L

/-- A basic pattern: a sequence of positive even integers exactly two of which are `≡ 2 (mod 4)`. -/
def IsBasic (L : List ℕ) : Prop :=
  (∀ x ∈ L, 0 < x ∧ Even x) ∧ (L.filter (fun x => x % 4 = 2)).length = 2

/-! ### Colourings. Levels are `Fin T` with sizes `m : Fin T → ℕ`; colour `true` is ladder `A`,
`false` is ladder `B`. -/

/-- `A_{<k}`: total size of the `A`-levels strictly below `k`. -/
def sumABelow {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) (k : Fin T) : ℕ :=
  ∑ i ∈ univ.filter (fun i => i < k ∧ c i = true), m i

/-- `B_{>k}`: total size of the `B`-levels strictly above `k`. -/
def sumBAbove {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) (k : Fin T) : ℕ :=
  ∑ i ∈ univ.filter (fun i => k < i ∧ c i = false), m i

/-- `α(c)`: total size of the `A`-levels. -/
def sumA {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) : ℕ :=
  ∑ i ∈ univ.filter (fun i => c i = true), m i

/-- `β(c)`: total size of the `B`-levels. -/
def sumB {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) : ℕ :=
  ∑ i ∈ univ.filter (fun i => c i = false), m i

/-- A configuration for `e` (Section 5): every `A`-level `k` has `A_{<k} + B_{>k} ≤ e`, and every
`B`-level `k` has `A_{<k} + B_{>k} + m_k > e`. -/
def IsConfiguration {T : ℕ} (m : Fin T → ℕ) (e : ℕ) (c : Fin T → Bool) : Prop :=
  ∀ k : Fin T, (c k = true → sumABelow m c k + sumBAbove m c k ≤ e) ∧
    (c k = false → e < sumABelow m c k + sumBAbove m c k + m k)

/-- A valid colouring (Section 4) of levels whose sizes sum to `4u`, with `u` passed explicitly:
for consecutive levels `k, k+1`, (V1) if `c k = A` and `c (k+1) = B` then
`A_{<k} + B_{>k+1} < 3u`; (V2) if `c k = B` and `c (k+1) = A` then
`A_{<k} + B_{>k+1} + m_k + m_{k+1} > 3u`. -/
def IsValidColouring {T : ℕ} (m : Fin T → ℕ) (u : ℕ) (c : Fin T → Bool) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < T),
    (c ⟨k, by omega⟩ = true → c ⟨k + 1, hk⟩ = false →
      sumABelow m c ⟨k, by omega⟩ + sumBAbove m c ⟨k + 1, hk⟩ < 3 * u) ∧
    (c ⟨k, by omega⟩ = false → c ⟨k + 1, hk⟩ = true →
      3 * u < sumABelow m c ⟨k, by omega⟩ + sumBAbove m c ⟨k + 1, hk⟩ + m ⟨k, by omega⟩ +
        m ⟨k + 1, hk⟩)

end KarpovKarabekyan2026


