-- Prove2me | solution 1 for P07SymplecticGridTensorFactorization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:31:11.592628+00:00
-- url     : https://prove2.me/submissions/3d2f8e1c-7f39-4a2a-a6e3-337dfe0e5a2f

import Definitions.hex_c6.hex_fe.Def_P07SymplecticGrid
set_option autoImplicit false

namespace P07Segre

private theorem eq_of_sum_zero {x y : F2} (h : x + y = 0) : x = y := by
  have h' := (CharTwo.add_eq_iff_eq_add).mp h
  simpa using h'

/-- A bilinear grid in a four-dimensional symplectic space, isotropic in each
    row and column and containing a normalized symplectic grid, factors as the
    tensor product of two two-dimensional linear coordinate maps. -/
theorem symplectic_grid_factors
    {A B : Type*} [AddCommGroup A] [Module F2 A] [AddCommGroup B] [Module F2 B]
    (v : A →ₗ[F2] B →ₗ[F2] FourSpace)
    (a0 a1 : A) (b0 b1 : B)
    (h00 : v a0 b0 = ![1, 0, 0, 0])
    (h01 : v a0 b1 = ![0, 1, 0, 0])
    (h10 : v a1 b0 = ![0, 0, 1, 0])
    (h11 : v a1 b1 = ![0, 0, 0, 1])
    (hrow : ∀ a b b', symp (v a b) (v a b') = 0)
    (hcol : ∀ b a a', symp (v a b) (v a' b) = 0) :
    ∀ a b, v a b =
      ![(v a b0) 0 * (v a0 b) 0, (v a b0) 0 * (v a0 b) 1,
        (v a b0) 2 * (v a0 b) 0, (v a b0) 2 * (v a0 b) 1] := by
  have r02 (b : B) : (v a0 b) 2 = 0 := by
    have h := hrow a0 b b1
    rw [h01] at h
    simpa [symp] using h
  have r03 (b : B) : (v a0 b) 3 = 0 := by
    have h := hrow a0 b b0
    rw [h00] at h
    simpa [symp] using h
  have r10 (b : B) : (v a1 b) 0 = 0 := by
    have h := hrow a1 b b1
    rw [h11] at h
    simpa [symp] using h
  have r11 (b : B) : (v a1 b) 1 = 0 := by
    have h := hrow a1 b b0
    rw [h10] at h
    simpa [symp] using h
  have c01 (a : A) : (v a b0) 1 = 0 := by
    have h := hcol b0 a a1
    rw [h10] at h
    simpa [symp] using h
  have c03 (a : A) : (v a b0) 3 = 0 := by
    have h := hcol b0 a a0
    rw [h00] at h
    simpa [symp] using h
  have c10 (a : A) : (v a b1) 0 = 0 := by
    have h := hcol b1 a a1
    rw [h11] at h
    simpa [symp] using h
  have c12 (a : A) : (v a b1) 2 = 0 := by
    have h := hcol b1 a a0
    rw [h01] at h
    simpa [symp] using h
  have gamma0 (b : B) : (v a1 b) 2 = (v a0 b) 0 := by
    apply (eq_of_sum_zero (x := (v a0 b) 0) (y := (v a1 b) 2) ?_).symm
    have h := hrow (a0 + a1) b b1
    simpa [symp, h01, h11, r02 b, r10 b, map_add] using h
  have gamma1 (b : B) : (v a1 b) 3 = (v a0 b) 1 := by
    apply eq_of_sum_zero (x := (v a1 b) 3) (y := (v a0 b) 1)
    have h := hrow (a0 + a1) b b0
    simpa [symp, h00, h10, r03 b, r11 b, map_add] using h
  have alpha0 (a : A) : (v a b1) 1 = (v a b0) 0 := by
    apply (eq_of_sum_zero (x := (v a b0) 0) (y := (v a b1) 1) ?_).symm
    have h := hcol (b0 + b1) a a1
    simpa [symp, h10, h11, c01 a, c10 a, map_add] using h
  have alpha1 (a : A) : (v a b1) 3 = (v a b0) 2 := by
    apply eq_of_sum_zero (x := (v a b1) 3) (y := (v a b0) 2)
    have h := hcol (b0 + b1) a a0
    simpa [symp, h00, h01, c03 a, c12 a, map_add] using h
  have cross (a a' : A) (b b' : B) :
      symp (v a b) (v a' b') = symp (v a b') (v a' b) := by
    apply eq_of_sum_zero
    have h := hrow (a + a') b b'
    have ha := hrow a b b'
    have ha' := hrow a' b b'
    simp only [map_add, LinearMap.add_apply] at h
    simp only [symp, Pi.add_apply] at h ha ha' ⊢
    linear_combination h - ha - ha'
  intro a b
  have k3 : (v a b) 3 = (v a b0) 2 * (v a0 b) 1 := by
    have h := cross a a0 b b0
    simpa [symp, h00, c01 a, c03 a, r02 b, r03 b] using h
  have k2 : (v a b) 2 = (v a b0) 2 * (v a0 b) 0 := by
    have h := cross a a0 b b1
    simpa [symp, h01, c10 a, c12 a, alpha1 a, r02 b, r03 b] using h
  have k1 : (v a b) 1 = (v a b0) 0 * (v a0 b) 1 := by
    have h := cross a a1 b b0
    simpa [symp, h10, c01 a, c03 a, r10 b, r11 b, gamma1 b] using h
  have k0 : (v a b) 0 = (v a b0) 0 * (v a0 b) 0 := by
    have h := cross a a1 b b1
    simpa [symp, h11, c10 a, c12 a, alpha0 a, r10 b, r11 b, gamma0 b] using h
  funext i
  fin_cases i <;> simp [k0, k1, k2, k3]

end P07Segre

theorem solution {A B : Type*} [AddCommGroup A] [Module P07Segre.F2 A]
    [AddCommGroup B] [Module P07Segre.F2 B]
    (v : A →ₗ[P07Segre.F2] B →ₗ[P07Segre.F2] P07Segre.FourSpace)
    (a0 a1 : A) (b0 b1 : B)
    (h00 : v a0 b0 = ![1, 0, 0, 0])
    (h01 : v a0 b1 = ![0, 1, 0, 0])
    (h10 : v a1 b0 = ![0, 0, 1, 0])
    (h11 : v a1 b1 = ![0, 0, 0, 1])
    (hrow : ∀ a b b', P07Segre.symp (v a b) (v a b') = 0)
    (hcol : ∀ b a a', P07Segre.symp (v a b) (v a' b) = 0) :
    ∀ a b, v a b =
      ![(v a b0) 0 * (v a0 b) 0, (v a b0) 0 * (v a0 b) 1,
        (v a b0) 2 * (v a0 b) 0, (v a b0) 2 * (v a0 b) 1] :=
  P07Segre.symplectic_grid_factors v a0 a1 b0 b1 h00 h01 h10 h11 hrow hcol

#print axioms solution
