-- Prove2me | solution 1 for HolmesPeres2026.eq43_binom
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:07:16.967863+00:00
-- url     : https://prove2.me/submissions/045c2d41-83db-48d8-a26b-90c501a225e6

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

theorem solution (m j : ℕ) (s : ℝ) :
    s * deriv (fun s => binomP m j s) s =
      (j : ℝ) * binomP m j s - ((j : ℝ) + 1) * binomP m (j + 1) s := by
  have hd : HasDerivAt (fun s : ℝ => binomP m j s)
      ((m.choose j : ℝ) * ((j : ℝ) * s ^ (j - 1)) * (1 - s) ^ (m - j) +
        (m.choose j : ℝ) * s ^ j * (((m - j : ℕ) : ℝ) * (1 - s) ^ (m - j - 1) * (-1))) s := by
    unfold binomP
    have h1 : HasDerivAt (fun s : ℝ => (m.choose j : ℝ) * s ^ j)
        ((m.choose j : ℝ) * ((j : ℝ) * s ^ (j - 1))) s :=
      (hasDerivAt_pow j s).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h3 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m - j))
        (((m - j : ℕ) : ℝ) * (1 - s) ^ (m - j - 1) * (-1)) s := h2.pow (m - j)
    exact h1.mul h3
  rw [hd.deriv]
  unfold binomP
  have hch : ((j : ℝ) + 1) * (m.choose (j + 1) : ℝ) = (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by
    have := Nat.choose_succ_right_eq m j
    have h' : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
      rw [this]
    push_cast at h'
    linarith
  have hpow : s * ((j : ℝ) * s ^ (j - 1)) = (j : ℝ) * s ^ j := by
    cases j with
    | zero => simp
    | succ i =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hsub : m - (j + 1) = m - j - 1 := by omega
  rw [hsub]
  linear_combination (m.choose j : ℝ) * (1 - s) ^ (m - j) * hpow +
    s ^ (j + 1) * (1 - s) ^ (m - j - 1) * hch
