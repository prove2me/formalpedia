-- Prove2me | solution 1 for LefebvreLemmas.alg_sq_sub_self_central_comm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:49.287805+00:00
-- url     : https://prove2.me/submissions/51b9d4dd-4d18-4432-b05f-ccde73a7382d

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (h : ∀ x y : R, (x * x - x) * y = y * (x * x - x)) (a b : R) :
    a * b = b * a := by
  let Z : R → Prop := fun c => ∀ y, c * y = y * c
  have Zsub : ∀ c d, Z c → Z d → Z (c - d) := fun c d hc hd y => by
    rw [sub_mul, mul_sub, hc y, hd y]
  have cZ : ∀ x, Z (x * x - x) := h
  have anti : ∀ x y, Z (x * y + y * x) := fun x y => by
    have e : x * y + y * x = ((x + y) * (x + y) - (x + y)) - (x * x - x) - (y * y - y) := by
      noncomm_ring
    rw [e]
    exact Zsub _ _ (Zsub _ _ (cZ _) (cZ _)) (cZ _)
  have sq : ∀ x y, x * x * y = y * (x * x) := fun x y => by
    have hz := anti x y x
    calc x * x * y = x * (x * y + y * x) - x * y * x := by noncomm_ring
      _ = (x * y + y * x) * x - x * y * x := by rw [hz]
      _ = y * (x * x) := by noncomm_ring
  have hZ : Z (a * a - (a * a - a)) := Zsub _ _ (fun y => sq a y) (cZ a)
  rw [show a * a - (a * a - a) = a by abel] at hZ
  exact hZ b
