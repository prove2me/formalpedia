-- Prove2me | solution 1 for cousin_semiprime_infinite_iff
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-12-04T04:21:55.795771+00:00
-- url     : https://prove2.me/submissions/14bdd0d5-856d-448f-942c-6136771e8b6b

import Mathlib
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime

/-! # Solution — cousin semiprime infinitude iff cousin prime pair infinitude

Target `cousin_semiprime_infinite_iff`.

The map `p ↦ p (p + 4)` is a bijection from the cousin prime pairs onto the cousin
semiprimess, so infinitude transports across it in both directions.  Surjectivity is
definitional unpacking of `IsCousinSemiprime`; injectivity rests on the discriminant identity

    4 ^ 2 + 4 * p * (p + 4) = (2 * p + 4) ^ 2

which turns `√(16 + 4n)` into `2 * p + 4` and hence recovers the lower hinge `p`. -/

theorem solution :
    {n : ℕ | IsCousinSemiprime n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + 4).Prime}.Infinite := by
  -- `p ↦ p (p + 4)` is injective on the cousin prime pairs (indeed on all of `ℕ`).
  have hinj : Set.InjOn (fun p : ℕ => p * (p + 4)) {p : ℕ | p.Prime ∧ (p + 4).Prime} := by
    intro x _ y _ hfeq
    have hfeq' : x * (x + 4) = y * (y + 4) := hfeq
    have h1 : 4 ^ 2 + 4 * (x * (x + 4)) = 4 ^ 2 + 4 * (y * (y + 4)) := by rw [hfeq']
    rw [show 4 ^ 2 + 4 * (x * (x + 4)) = (2 * x + 4) ^ 2 by ring,
        show 4 ^ 2 + 4 * (y * (y + 4)) = (2 * y + 4) ^ 2 by ring] at h1
    have h2 : Nat.sqrt ((2 * x + 4) ^ 2) = Nat.sqrt ((2 * y + 4) ^ 2) :=
      congrArg Nat.sqrt h1
    rw [Nat.sqrt_eq' (2 * x + 4), Nat.sqrt_eq' (2 * y + 4)] at h2
    omega
  -- The two sets are the same set: unpack `IsCousinSemiprime` in both directions.
  have heq : {n : ℕ | IsCousinSemiprime n} =
      (fun p : ℕ => p * (p + 4)) '' {p : ℕ | p.Prime ∧ (p + 4).Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨p, hp, hq, hn⟩
      exact ⟨p, ⟨hp, hq⟩, hn.symm⟩
    · rintro ⟨p, hmem, hn⟩
      exact ⟨p, hmem.1, hmem.2, hn.symm⟩
  rw [heq]
  exact Set.infinite_image_iff hinj
