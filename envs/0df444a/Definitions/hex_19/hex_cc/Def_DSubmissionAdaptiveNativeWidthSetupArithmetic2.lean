-- Prove2me | Definitions.hex_19.hex_cc.Def_DSubmissionAdaptiveNativeWidthSetupArithmetic2
-- name    : DSubmissionAdaptiveNativeWidthSetupArithmetic2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:33:52.706782+00:00
-- url     : https://prove2.me/theorems/19cc3083-fbac-5f05-a834-ae0cb2fee9ee
-- title:
--   D module Submission.AdaptiveNative.WidthSetupArithmetic
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_a6.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinary2

set_option autoImplicit true
set_option maxHeartbeats 2000000
/-! # Positive polynomial and linear-volume bounds for width preparation costs -/
namespace AdaptiveDFT.WidthSetupArithmetic
open Finset
def Small (N x e : ℕ) := x ≤ N^e
def Linear (N V x e : ℕ) := x ≤ N^e*V
theorem small_var {N x : ℕ} (h : x ≤ N) : Small N x 1 := by simpa [Small] using h
theorem small_add {N x y p q : ℕ} (hN : 2 ≤ N) (a : Small N x p) (b : Small N y q) :
    Small N (x+y) (p+q+1) := by
  have h1 := a.trans (Nat.pow_le_pow_right (show 0<N by omega) (show p ≤ p+q by omega))
  have h2 := b.trans (Nat.pow_le_pow_right (show 0<N by omega) (show q ≤ p+q by omega))
  unfold Small
  rw [pow_succ]
  nlinarith only [h1,h2,Nat.mul_le_mul_left (N^(p+q)) hN]
theorem small_mul {N x y p q : ℕ} (a : Small N x p) (b : Small N y q) :
    Small N (x*y) (p+q) := by simpa only [Small,pow_add] using Nat.mul_le_mul a b
theorem small_pow {N x p : ℕ} (d : ℕ) (a : Small N x p) : Small N (x^d) (p*d) := by
  simpa only [Small,pow_mul] using Nat.pow_le_pow_left a d
theorem small_div {N x d p : ℕ} (a : Small N x p) : Small N (x/d) p := (Nat.div_le_self ..).trans a
theorem small_sub {N x d p : ℕ} (a : Small N x p) : Small N (x-d) p := (Nat.sub_le ..).trans a
theorem small_max {N x y p q : ℕ} (hN : 2 ≤ N) (a : Small N x p) (b : Small N y q) :
    Small N (max x y) (p+q+1) := (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (small_add hN a b)
theorem small_le {N x p q : ℕ} (a : Small N x p) (hN : 2 ≤ N) (h : p ≤ q) : Small N x q :=
  a.trans (Nat.pow_le_pow_right (by omega) h)
theorem linearVar (N V : ℕ) : Linear N V V 0 := by simp [Linear]
theorem linearSmall {N V x p : ℕ} (hv : 0<V) (a : Small N x p) : Linear N V x p :=
  a.trans (Nat.le_mul_of_pos_right _ hv)
theorem linear_add {N V x y p q : ℕ} (hN : 2 ≤ N) (a : Linear N V x p) (b : Linear N V y q) :
    Linear N V (x+y) (p+q+1) := by
  have h1 : x≤N^(p+q)*V := a.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : y≤N^(p+q)*V := b.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold Linear
  rw [pow_succ]
  nlinarith only [h1,h2,Nat.mul_le_mul_left (N^(p+q)*V) hN]
theorem linear_mul {N V x y p q : ℕ} (a : Small N x p) (b : Linear N V y q) :
    Linear N V (x*y) (p+q) := (Nat.mul_le_mul a b).trans_eq (by rw [pow_add]; ring)
theorem linear_mul' {N V x y p q : ℕ} (a : Linear N V x p) (b : Small N y q) :
    Linear N V (x*y) (p+q) := (Nat.mul_le_mul a b).trans_eq (by rw [pow_add]; ring)
theorem linear_max {N V x y p q : ℕ} (hN : 2 ≤ N) (a : Linear N V x p) (b : Linear N V y q) :
    Linear N V (max x y) (p+q+1) := (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (linear_add hN a b)
theorem linear_le {N V x p q : ℕ} (a : Linear N V x p) (hN : 2 ≤ N) (h : p ≤ q) : Linear N V x q :=
  a.trans (Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by omega) h))

theorem small_sum {N t p q : ℕ} {v : ℕ → ℕ} (a : Small N t p) (b : ∀ i<t, Small N (v i) q) :
    Small N (∑ i ∈ range t,v i) (p+q) := by
  have h := sum_le_sum (s:=range t) fun i hi => b i (mem_range.mp hi)
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at h
  exact h.trans ((Nat.mul_le_mul_right _ a).trans_eq (pow_add ..).symm)
theorem linear_sum {N V t p q : ℕ} {v : ℕ → ℕ} (a : Small N t p) (b : ∀ i<t, Linear N V (v i) q) :
    Linear N V (∑ i ∈ range t,v i) (p+q) := by
  have h := sum_le_sum (s:=range t) fun i hi => b i (mem_range.mp hi)
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at h
  exact h.trans (linear_mul a (le_refl (N^q*V) : Linear N V (N^q*V) q))


