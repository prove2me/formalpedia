-- Prove2me | solution 1 for LefebvreLemmas.alg_int_matrix_odd_det
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:10.444744+00:00
-- url     : https://prove2.me/submissions/35950924-490f-4580-805e-4cf3305c7257

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (h : ∀ i j, Even (A i j - (1 : Matrix n n ℤ) i j)) : Odd A.det := by
  have hmap : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
    ext i j
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp (h i j))
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq] at hx ⊢
      first | exact hx | linear_combination hx
    · simpa [Matrix.one_apply_ne hij] using hx
  have hdet : ((A.det : ℤ) : ZMod 2) = 1 := by
    have e := RingHom.map_det (Int.castRingHom (ZMod 2)) A
    rw [hmap, Matrix.det_one] at e
    simpa using e
  rcases Int.emod_two_eq_zero_or_one A.det with h0 | h1
  · exfalso
    have e : A.det = 2 * (A.det / 2) := by omega
    rw [e] at hdet
    push_cast at hdet
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at hdet
    exact zero_ne_one hdet
  · exact Int.odd_iff.mpr h1
