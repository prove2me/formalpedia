-- Prove2me | solution 1 for LefebvreLemmas.alg_fourth_power_eq_self_ring_comm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:24.862121+00:00
-- url     : https://prove2.me/submissions/82e335fc-9891-469d-a405-ff626ed4b40c

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (h : ∀ x : R, x ^ 4 = x) (a b : R) : a * b = b * a := by
  have h4 : ∀ x : R, x * x * x * x = x := fun x => by
    have hx := h x
    rwa [show x ^ 4 = x * x * x * x by noncomm_ring] at hx
  have red : ∀ x : R, x * x = 0 → x = 0 := fun x hx => by
    rw [← h4 x, hx, zero_mul, zero_mul]
  have two : ∀ x : R, x + x = 0 := fun x => by
    have e : (-x) * (-x) * (-x) * (-x) = x * x * x * x := by noncomm_ring
    rw [h4, h4] at e
    calc x + x = x + -x := by rw [e]
      _ = 0 := add_neg_cancel x
  have idem : ∀ e y : R, e * e = e → e * y = y * e := by
    intro e y he
    have k1 : e * y - e * y * e = 0 := red _ (by
      calc (e * y - e * y * e) * (e * y - e * y * e)
          = e * y * e * y - e * y * e * y * e - e * y * (e * e) * y
              + e * y * (e * e) * y * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    have k2 : y * e - e * y * e = 0 := red _ (by
      calc (y * e - e * y * e) * (y * e - e * y * e)
          = y * e * y * e - y * (e * e) * y * e - e * y * e * y * e
              + e * y * (e * e) * y * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    rw [sub_eq_zero.mp k1, sub_eq_zero.mp k2]
  let Z : R → Prop := fun c => ∀ y, c * y = y * c
  have Zsub : ∀ c d, Z c → Z d → Z (c - d) := fun c d hc hd y => by
    rw [sub_mul, mul_sub, hc y, hd y]
  have cZ : ∀ x, Z (x * x + x) := fun x y => idem _ y (by
    calc (x * x + x) * (x * x + x) = x * x * x * x + (x * x * x + x * x * x) + x * x := by
          noncomm_ring
      _ = x * x + x := by rw [h4, two (x * x * x)]; abel)
  have anti : ∀ x y, Z (x * y + y * x) := fun x y => by
    have e : x * y + y * x = ((x + y) * (x + y) + (x + y)) - (x * x + x) - (y * y + y) := by
      noncomm_ring
    rw [e]
    exact Zsub _ _ (Zsub _ _ (cZ _) (cZ _)) (cZ _)
  have sq : ∀ x y, x * x * y = y * (x * x) := fun x y => by
    have hz := anti x y x
    calc x * x * y = x * (x * y + y * x) - x * y * x := by noncomm_ring
      _ = (x * y + y * x) * x - x * y * x := by rw [hz]
      _ = y * (x * x) := by noncomm_ring
  have hZ : Z (a * a + a - a * a) := Zsub _ _ (cZ a) (fun y => sq a y)
  rw [show a * a + a - a * a = a by abel] at hZ
  exact hZ b
