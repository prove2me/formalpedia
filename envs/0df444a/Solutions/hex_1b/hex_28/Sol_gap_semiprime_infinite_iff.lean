-- Prove2me | solution 1 for gap_semiprime_infinite_iff
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-12-04T04:21:54.886153+00:00
-- url     : https://prove2.me/submissions/144d674f-2825-4a21-9e03-3fd1f31a0d2f

import Mathlib
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime

/-! # Solution — gap semiprime infinitude iff prime pair infinitude

Target `gap_semiprime_infinite_iff`.

The map `p ↦ p (p + k)` is a bijection from the prime pairs `(p, p + k)` onto the gap-`k`
semiprimess, so infinitude transports across it in both directions.  Surjectivity is
definitional unpacking of `IsGapSemiprime`; the substantive half is injectivity, which rests
on the discriminant identity

    k ^ 2 + 4 * p * (p + k) = (2 * p + k) ^ 2

turning `√(k ^ 2 + 4n)` into `2 * p + k` and hence recovering the hinge `p`. -/

theorem solution (k : ℕ) :
    {n : ℕ | IsGapSemiprime k n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + k).Prime}.Infinite := by
  -- `p ↦ p (p + k)` is injective on the prime pairs (indeed on all of `ℕ`).
  have hinj : Set.InjOn (fun p : ℕ => p * (p + k)) {p : ℕ | p.Prime ∧ (p + k).Prime} := by
    intro x _ y _ hfeq
    have hfeq' : x * (x + k) = y * (y + k) := hfeq
    have h1 : k ^ 2 + 4 * (x * (x + k)) = k ^ 2 + 4 * (y * (y + k)) := by rw [hfeq']
    rw [show k ^ 2 + 4 * (x * (x + k)) = (2 * x + k) ^ 2 by ring,
        show k ^ 2 + 4 * (y * (y + k)) = (2 * y + k) ^ 2 by ring] at h1
    have h2 : Nat.sqrt ((2 * x + k) ^ 2) = Nat.sqrt ((2 * y + k) ^ 2) :=
      congrArg Nat.sqrt h1
    rw [Nat.sqrt_eq' (2 * x + k), Nat.sqrt_eq' (2 * y + k)] at h2
    omega
  -- The two sets are the same set: unpack `IsGapSemiprime` in both directions.
  have heq : {n : ℕ | IsGapSemiprime k n} =
      (fun p : ℕ => p * (p + k)) '' {p : ℕ | p.Prime ∧ (p + k).Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨p, hp, hq, hn⟩
      exact ⟨p, ⟨hp, hq⟩, hn.symm⟩
    · rintro ⟨p, hmem, hn⟩
      exact ⟨p, hmem.1, hmem.2, hn.symm⟩
  rw [heq]
  exact Set.infinite_image_iff hinj
