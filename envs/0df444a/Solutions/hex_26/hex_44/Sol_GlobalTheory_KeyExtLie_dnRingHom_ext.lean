-- Prove2me | solution 1 for GlobalTheory.KeyExtLie.dnRingHom_ext
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:38:30.224536+00:00
-- url     : https://prove2.me/submissions/37992890-1bc2-4fb4-aab4-ed94bb52cf2c

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R S : Type} [CommRing R] [CommRing S] {f f' : DualNumber R →+* S} (h1 : ∀ a, f (TrivSqZeroExt.inl a) = f' (TrivSqZeroExt.inl a)) (h2 : f DualNumber.eps = f' DualNumber.eps) : f = f' := by
  refine RingHom.ext fun x => ?_
  have key : ∀ a : R, (TrivSqZeroExt.inr a : DualNumber R) = TrivSqZeroExt.inl a * DualNumber.eps := by
    intro a
    unfold DualNumber.eps
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, map_add, map_add, key, map_mul, map_mul, h1, h1, h2]
