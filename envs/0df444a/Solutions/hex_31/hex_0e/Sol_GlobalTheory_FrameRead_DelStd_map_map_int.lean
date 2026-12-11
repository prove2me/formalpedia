-- Prove2me | solution 1 for GlobalTheory.FrameRead.DelStd.map_map_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:34:43.384599+00:00
-- url     : https://prove2.me/submissions/c318b446-ad49-4874-bd59-d1e6fa3a3588

import Mathlib
set_option autoImplicit false
theorem solution {σ R C : Type} [CommRing R] [CommRing C] (f : R →+* C) (b : MvPolynomial σ ℤ) :
    MvPolynomial.map f (MvPolynomial.map (Int.castRingHom R) b) = MvPolynomial.map (Int.castRingHom C) b := by
  rw [MvPolynomial.map_map]
  rw [show f.comp (Int.castRingHom R) = Int.castRingHom C from RingHom.ext_int _ _]
