-- Prove2me | solution 1 for KhuranaMittal2026.sr1_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:21:54.223717+00:00
-- url     : https://prove2.me/submissions/2c6b93a1-94cb-476c-b8fb-48676b69e1cc

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib
namespace KhuranaMittal2026

theorem _root_.solution {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hs : StableRangeOne R) : StableRangeOne S := by
  intro a b ⟨r, s, h⟩
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  obtain ⟨r', rfl⟩ := hf r
  obtain ⟨s', rfl⟩ := hf s
  obtain ⟨c, hc⟩ := hs a' (b' * s' - (a' * r' + b' * s' - 1)) ⟨r', 1, by rw [mul_one]; abel⟩
  refine ⟨f s' * f c, ?_⟩
  have := hc.map f
  have key : f (b' * s' - (a' * r' + b' * s' - 1)) = f b' * f s' := by
    rw [map_sub, map_sub, map_add, map_mul, map_mul, map_one, h, sub_self, sub_zero]
  rw [map_add, map_mul, key] at this
  simpa [mul_assoc] using this

end KhuranaMittal2026

