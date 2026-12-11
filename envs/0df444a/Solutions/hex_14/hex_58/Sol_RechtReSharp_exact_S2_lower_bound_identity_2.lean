-- Prove2me | solution 2 for RechtReSharp.exact_S2_lower_bound_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:45:43.343022+00:00
-- url     : https://prove2.me/submissions/4f3c1594-1436-4468-9c24-4316127c8193

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Mathlib

open RechtReSharp

lemma ps1 (k : Nat) : 2 * powSum 1 k = (k:Int) * ((k:Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ k ih => simp only [powSum]; push_cast; linear_combination ih
lemma ps2 (k : Nat) : 6 * powSum 2 k = ((k:Int) - 1) * k * (2 * k - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ k ih => simp only [powSum]; push_cast; linear_combination ih
lemma ps3 (k : Nat) : 4 * powSum 3 k = (k:Int)^2 * ((k:Int) - 1)^2 := by
  induction k with
  | zero => simp [powSum]
  | succ k ih => simp only [powSum]; push_cast; linear_combination ih
lemma ps4 (k : Nat) : 30 * powSum 4 k = ((k:Int) - 1) * k * (2 * k - 1) * (3 * k^2 - 3 * k - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ k ih => simp only [powSum]; push_cast; linear_combination ih

theorem solution (k : Nat) (n : Int) :
    1080 * (B1 k n * B1 k n * powSum 2 k - B2 k n * powSum 1 k * powSum 1 k) =
      (k : Int) * (k : Int) * (k : Int) *
      ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) *
      ((k : Int) - 2) * ((k : Int) + 1) * (15 * n - 14 * (k : Int) + 7) := by
  have h1 := ps1 k
  have h2 := ps2 k
  have h3 := ps3 k
  have h4 := ps4 k
  have q1 : (powSum 1 k : ℚ) = (k:ℚ) * ((k:ℚ) - 1) / 2 := by
    have := congrArg (fun x : Int => (x:ℚ)) h1; push_cast at this; linarith
  have q2 : (powSum 2 k : ℚ) = ((k:ℚ) - 1) * k * (2 * k - 1) / 6 := by
    have := congrArg (fun x : Int => (x:ℚ)) h2; push_cast at this; linarith
  have q3 : (powSum 3 k : ℚ) = (k:ℚ)^2 * ((k:ℚ) - 1)^2 / 4 := by
    have := congrArg (fun x : Int => (x:ℚ)) h3; push_cast at this; linarith
  have q4 : (powSum 4 k : ℚ) = ((k:ℚ) - 1) * k * (2 * k - 1) * (3 * k^2 - 3 * k - 1) / 30 := by
    have := congrArg (fun x : Int => (x:ℚ)) h4; push_cast at this; linarith
  have : ((1080 * (B1 k n * B1 k n * powSum 2 k - B2 k n * powSum 1 k * powSum 1 k) : Int) : ℚ) =
      (((k : Int) * (k : Int) * (k : Int) *
      ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) *
      ((k : Int) - 2) * ((k : Int) + 1) * (15 * n - 14 * (k : Int) + 7) : Int) : ℚ) := by
    simp only [B1, B2]
    push_cast
    rw [q1, q2, q3, q4]
    ring
  exact_mod_cast this
