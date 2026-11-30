-- Prove2me | solution 1 for UpperTheory.N.Num.cBL_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:13.180942+00:00
-- url     : https://prove2.me/submissions/3425384c-4cf9-44bd-90a4-ee8b475d738b

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num

theorem aux_lam_ge {l s : ℕ} {h : ℝ} (hl : 2 ≤ l) (hh : 1 ≤ h) : (s : ℝ) + 1 ≤ lam l s h := by
  unfold lam
  have : 0 ≤ Real.logb l (2 * h) := Real.logb_nonneg (by exact_mod_cast hl) (by linarith)
  linarith

theorem aux_log_le {l : ℕ} (hl : 2 ≤ l) {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hn : (n : ℝ) ≤ y) :
    (Nat.log l n : ℝ) ≤ Real.logb l y := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.log_zero_right, Nat.cast_zero]
    exact Real.logb_nonneg hl1 hy
  · refine (Real.natLog_le_logb n l).trans ?_
    exact (Real.logb_le_logb hl1 (by exact_mod_cast h0) (by linarith)).mpr hn

theorem aux_logb4 {l : ℕ} (hl : 2 ≤ l) {y : ℝ} (hy : 1 ≤ y) : Real.logb l (8 * y) ≤ Real.logb l (2 * y) + 2 := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl
  have e : (8:ℝ) * y = (2 * y) * 4 := by ring
  rw [e, Real.logb_mul (by positivity) (by norm_num)]
  have h4 : Real.logb l 4 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow hl1 (by norm_num)]
    have : ((l:ℝ)) ^ (2:ℝ) = (l:ℝ)^2 := by rw [← Real.rpow_natCast]; norm_num
    rw [this]
    have : (2:ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  linarith

theorem aux_lamN {l N h : ℕ} {y : ℝ} (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) :
    (lamN l N h : ℝ) ≤ 3 * lam l (sN l N) y := by
  have h1 : (Nat.log l (2 * h) : ℝ) ≤ Real.logb l (8 * y) :=
    aux_log_le hl (by linarith) (by push_cast; linarith)
  have h2 : (Nat.log l N : ℝ) ≤ Real.logb l (8 * y) := aux_log_le hl (by linarith) hN
  have h3 := aux_logb4 hl hy
  have h4 : 0 ≤ Real.logb l (2 * y) := Real.logb_nonneg (by exact_mod_cast hl) (by linarith)
  have hs : (1:ℝ) ≤ (sN l N : ℝ) := by
    have : 1 ≤ sN l N := le_max_left _ _
    exact_mod_cast this
  unfold lamN lam
  push_cast
  linarith
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}
theorem _root_.solution (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) {n t : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (hn : (n : ℝ) ≤ 2 * a) (ht : 1 ≤ t) :
    (cBL l N h n t : ℝ) ≤ 1000 * t * a * lam l (sN l N) y  := by
  have h1 := aux_lamN hl hy hh hN
  have hL : 0 ≤ lam l (sN l N) y := by
    have := aux_lam_ge (s := sN l N) hl hy
    have : (0:ℝ) ≤ (sN l N : ℝ) := Nat.cast_nonneg _
    linarith
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : ((n:ℝ) + 1) ≤ 3 * a := by linarith
  have h5 : ((t:ℝ) + 1) ≤ 2 * t := by linarith
  have h6 : ((t:ℝ) + 1) * ((n:ℝ) + 1) ≤ (2 * t) * (3 * a) := mul_le_mul h5 h2 (by positivity) (by positivity)
  have h3 : ((t:ℝ) + 1) * ((n:ℝ) + 1) * (lamN l N h : ℝ) ≤ (2 * t) * (3 * a) * (3 * lam l (sN l N) y) :=
    mul_le_mul h6 h1 (Nat.cast_nonneg _) (by positivity)
  have h4 : 0 ≤ (t:ℝ) * a * lam l (sN l N) y := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  unfold cBL
  push_cast
  nlinarith

