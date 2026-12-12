-- Prove2me | solution 1 for NonAbelianSidonDichotomy.sp1_structure_theorems
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:15:42.424418+00:00
-- url     : https://prove2.me/submissions/3f84ec15-0bdd-4d1b-a84b-f8b4d0e35be4

import Mathlib
import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} [DecidableEq G] (Gops : GroupOps G)
    (hsp : ∀ x y : G, Gops.mul x y ≠ Gops.mul y x → Gops.mul x x = Gops.mul y y) :
    (∀ x y w u : G, Gops.mul x w ≠ Gops.mul w x → Gops.mul y u ≠ Gops.mul u y →
      Gops.mul x x = Gops.mul y y) ∧
    (∀ x w z : G, Gops.mul x w ≠ Gops.mul w x → IsCentral Gops z →
      Gops.mul z z = Gops.one) ∧
    (∀ x y : G, Gops.mul x y ≠ Gops.mul y x →
      IsCentral Gops (Gops.mul x x) ∧
      Gops.mul (Gops.mul x x) (Gops.mul x x) = Gops.one ∧
      Gops.mul x x ≠ Gops.one ∧
      Gops.mul y x = Gops.mul (Gops.mul x y) (Gops.mul x x)) := by
  let inst : Group G :=
    { mul := Gops.mul, one := Gops.one, inv := Gops.inv
      mul_assoc := Gops.mul_assoc, one_mul := Gops.one_mul, mul_one := Gops.mul_one
      inv_mul_cancel := Gops.inv_mul }
  have em : ∀ x y : G, Gops.mul x y = x * y := fun _ _ => rfl
  have e1 : Gops.one = (1 : G) := rfl
  have hc : ∀ g : G, IsCentral Gops g ↔ ∀ h : G, g * h = h * g := fun g => Iff.rfl
  simp only [em, e1, hc]
  simp only [em] at hsp
  have P1 : ∀ x y w u : G, x*w ≠ w*x → y*u ≠ u*y → x*x = y*y := by
    intro x y w u hxw hyu
    by_cases h1 : y*w = w*y
    · by_cases h2 : x*u = u*x
      · have a1 : (x*y)*w ≠ w*(x*y) := by
          intro h; apply hxw
          have : x*w*y = w*x*y := by
            calc x*w*y = x*(w*y) := mul_assoc _ _ _
              _ = x*(y*w) := by rw [h1]
              _ = x*y*w := (mul_assoc _ _ _).symm
              _ = w*(x*y) := h
              _ = w*x*y := (mul_assoc _ _ _).symm
          exact mul_right_cancel this
        have a2 : (x*y)*u ≠ u*(x*y) := by
          intro h; apply hyu
          have : x*(y*u) = x*(u*y) := by
            calc x*(y*u) = x*y*u := (mul_assoc _ _ _).symm
              _ = u*(x*y) := h
              _ = (u*x)*y := (mul_assoc _ _ _).symm
              _ = (x*u)*y := by rw [h2]
              _ = x*(u*y) := mul_assoc _ _ _
          exact mul_left_cancel this
        have e1 := hsp _ _ a1
        have e2 := hsp x w hxw
        have e3 := hsp _ _ a2
        have e4 := hsp y u hyu
        exact e2.trans (e1.symm.trans (e3.trans e4.symm))
      · have := hsp x u h2
        have := hsp y u hyu
        simp_all
    · have := hsp y w h1
      have := hsp x w hxw
      simp_all
  have P2 : ∀ x w z : G, x*w ≠ w*x → (∀ h : G, z*h = h*z) → z*z = 1 := by
    intro x w z hxw hz
    have a : (x*z)*w ≠ w*(x*z) := by
      intro h; apply hxw
      have : x*w*z = w*x*z := by
        calc x*w*z = x*(w*z) := mul_assoc _ _ _
          _ = x*(z*w) := by rw [hz w]
          _ = x*z*w := (mul_assoc _ _ _).symm
          _ = w*(x*z) := h
          _ = w*x*z := (mul_assoc _ _ _).symm
      exact mul_right_cancel this
    have e1 := hsp _ _ a
    have e2 := hsp x w hxw
    have : x*x*(z*z) = x*x*1 := by
      calc x*x*(z*z) = x*z*(x*z) := by
            calc x*x*(z*z) = x*(x*z)*z := by simp only [mul_assoc]
              _ = x*(z*x)*z := by rw [hz x]
              _ = x*z*(x*z) := by simp only [mul_assoc]
        _ = x*x := by rw [e1, ← e2]
        _ = x*x*1 := (mul_one _).symm
    exact mul_left_cancel this
  have P3c : ∀ x y : G, x*y ≠ y*x → ∀ g : G, (x*x)*g = g*(x*x) := by
    intro x y hxy g
    by_cases h : x*g = g*x
    · calc x*x*g = x*(x*g) := mul_assoc _ _ _
        _ = x*(g*x) := by rw [h]
        _ = x*g*x := (mul_assoc _ _ _).symm
        _ = g*x*x := by rw [h]
        _ = g*(x*x) := mul_assoc _ _ _
    · have := hsp x g h
      rw [this]
      exact mul_assoc _ _ _
  refine ⟨P1, P2, ?_⟩
  intro x y hxy
  have cen := P3c x y hxy
  have hs : (x*x)*(x*x) = 1 := P2 x y (x*x) hxy cen
  have hyy : y*y = x*x := (hsp x y hxy).symm
  have n : (x*y)*x ≠ x*(x*y) := by
    intro h; apply hxy
    have : x*(y*x) = x*(x*y) := by rw [← mul_assoc]; exact h
    exact (mul_left_cancel this).symm
  have e := hsp _ _ n
  refine ⟨cen, hs, ?_, ?_⟩
  · intro h1
    have hy1 : y*y = 1 := hyy.trans h1
    have hx' : x⁻¹ = x := (eq_inv_of_mul_eq_one_left h1).symm
    have hy' : y⁻¹ = y := (eq_inv_of_mul_eq_one_left hy1).symm
    have e' : (x*y)*(x*y) = 1 := e.trans h1
    have := eq_inv_of_mul_eq_one_left e'
    rw [mul_inv_rev, hx', hy'] at this
    exact hxy this
  · have h3 : y*x*y = x := by
      have : x*(y*x*y) = x*x := by
        calc x*(y*x*y) = x*y*(x*y) := by simp only [mul_assoc]
          _ = x*x := e
      exact mul_left_cancel this
    have hyinv : y*(y*(x*x)) = 1 := by rw [← mul_assoc, hyy]; exact hs
    calc y*x = y*x*1 := (mul_one _).symm
      _ = y*x*(y*(y*(x*x))) := by rw [hyinv]
      _ = (y*x*y)*(y*(x*x)) := by simp only [mul_assoc]
      _ = x*(y*(x*x)) := by rw [h3]
      _ = x*y*(x*x) := (mul_assoc _ _ _).symm
