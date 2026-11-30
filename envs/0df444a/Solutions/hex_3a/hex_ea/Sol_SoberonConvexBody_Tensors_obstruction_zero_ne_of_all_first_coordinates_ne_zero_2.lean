-- Prove2me | solution 2 for SoberonConvexBody.Tensors.obstruction_zero_ne_of_all_first_coordinates_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:32.14615+00:00
-- url     : https://prove2.me/submissions/058d3637-0c42-465f-8af7-a553f591fb93

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
set_option maxHeartbeats 1000000 in
theorem _root_.solution
    (q : Fin 4 -> E4) (hactive : forall i, q i 0 ≠ 0) :
    obstruction 0 q ≠ 0  := by
  intro hz
  have hc : ∀ i : Fin 5, (SoberonConvexBody.Tensors.obstruction 0 q).ofLp i = 0 := by
    intro i; rw [hz]; rfl
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  have e3 := hc 3
  have e4 := hc 4
  simp [SoberonConvexBody.Tensors.obstruction, SoberonConvexBody.Tensors.A] at e0 e1 e2 e3 e4
  have sym : ∀ x y, SoberonConvexBody.Tensors.mForm x y = SoberonConvexBody.Tensors.mForm y x := by
    intro x y; unfold SoberonConvexBody.Tensors.mForm; ring
  simp only [SoberonConvexBody.Tensors.A0] at e0 e1 e2 e3
  simp only [SoberonConvexBody.Tensors.B, SoberonConvexBody.Tensors.nForm] at e4
  have a0 := hactive 0
  have a1 := hactive 1
  have a2 := hactive 2
  have a3 := hactive 3
  have mk : ∀ i j : Fin 4, ∃ m, SoberonConvexBody.Tensors.mForm (q i) (q j) = (q i) 0 * (q j) 0 * m := by
    intro i j
    refine ⟨SoberonConvexBody.Tensors.mForm (q i) (q j) / ((q i) 0 * (q j) 0), ?_⟩
    rw [mul_div_cancel₀]
    exact mul_ne_zero (hactive i) (hactive j)
  obtain ⟨u01, h01⟩ := mk 0 1
  obtain ⟨u02, h02⟩ := mk 0 2
  obtain ⟨u03, h03⟩ := mk 0 3
  obtain ⟨u12, h12⟩ := mk 1 2
  obtain ⟨u13, h13⟩ := mk 1 3
  obtain ⟨u23, h23⟩ := mk 2 3
  rw [h12, h13, h23] at e0
  rw [h02, h03, h23] at e1
  rw [h01, h03, h13] at e2
  rw [h01, h02, h12] at e3
  rw [h01, h02, h03, h12, h13, h23] at e4
  have t0 : u23 + u13 + u12 = 0 := by
    have : ((q 1) 0 * (q 2) 0 * (q 3) 0) * (u23 + u13 + u12) = 0 := by linear_combination 3 * e0
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero a1 a2) a3)
  have t1 : u23 + u03 + u02 = 0 := by
    have : ((q 0) 0 * (q 2) 0 * (q 3) 0) * (u23 + u03 + u02) = 0 := by linear_combination 3 * e1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero a0 a2) a3)
  have t2 : u13 + u03 + u01 = 0 := by
    have : ((q 0) 0 * (q 1) 0 * (q 3) 0) * (u13 + u03 + u01) = 0 := by linear_combination 3 * e2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero a0 a1) a3)
  have t3 : u12 + u02 + u01 = 0 := by
    have : ((q 0) 0 * (q 1) 0 * (q 2) 0) * (u12 + u02 + u01) = 0 := by linear_combination 3 * e3
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero a0 a1) a2)
  have k1 : u23 = u01 := by linarith only [t0,t1,t2,t3]
  have k2 : u13 = u02 := by linarith only [t0,t1,t2,t3]
  have k3 : u12 = u03 := by linarith only [t0,t1,t2,t3]
  have ksum : u01 + u02 + u03 = 0 := by linarith only [t0,t1,t2,t3]
  have hb : ((q 0) 0 * (q 1) 0 * (q 2) 0 * (q 3) 0) * ((u01+1)^2 + (u02+1)^2 + (u03+1)^2) = 0 := by
    rw [k1, k2, k3] at e4
    linear_combination 3 * e4
  have hs := (mul_eq_zero.1 hb).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 a1) a2) a3)
  have z1 : u01 + 1 = 0 := by nlinarith only [hs, sq_nonneg (u01+1), sq_nonneg (u02+1), sq_nonneg (u03+1)]
  have z2 : u02 + 1 = 0 := by nlinarith only [hs, sq_nonneg (u01+1), sq_nonneg (u02+1), sq_nonneg (u03+1)]
  have z3 : u03 + 1 = 0 := by nlinarith only [hs, sq_nonneg (u01+1), sq_nonneg (u02+1), sq_nonneg (u03+1)]
  linarith only [z1,z2,z3,ksum]

