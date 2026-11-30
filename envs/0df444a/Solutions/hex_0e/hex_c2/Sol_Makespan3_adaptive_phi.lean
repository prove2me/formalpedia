-- Prove2me | solution 1 for Makespan3.adaptive_phi
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T16:29:34.11175+00:00
-- url     : https://prove2.me/submissions/8b0986f9-9b46-499c-b9da-fb349b6cd7da

import Definitions.hex_99.hex_97.Def_Makespan3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open Makespan3

namespace Makespan3.PhiProof

theorem w_bounds {w : ℝ} (hw : RootW w) : 8037/10000 < w ∧ w < 8038/10000 := by
  unfold RootW at hw
  constructor
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8037/10000), sq_nonneg w]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8038/10000), sq_nonneg w]

theorem inner_pos {w m : ℝ} (hw1 : 8037/10000 < w) (hw2 : w < 8038/10000) (hm0 : 0 ≤ m)
    (hm : m ≤ 201/1000) :
    0 < 2*w^4 + 3*w^3 - w^2 - 1 - m * (2*w^3 + 2*w^2 - w + 2) := by
  have hb : 0 < 2*w^3 + 2*w^2 - w + 2 := by nlinarith
  have h1 : m * (2*w^3 + 2*w^2 - w + 2) ≤ 201/1000 * (2*w^3 + 2*w^2 - w + 2) :=
    mul_le_mul_of_nonneg_right hm hb.le
  have hw0 : 0 < w := by linarith
  have e2 : (8037/10000)^2 < w^2 := by nlinarith
  have e3 : (8037/10000)^3 < w^3 := by nlinarith
  have e4 : (8037/10000)^4 < w^4 := by nlinarith
  have f2 : w^2 < (8038/10000)^2 := by nlinarith
  have f3 : w^3 < (8038/10000)^3 := by nlinarith
  nlinarith

end Makespan3.PhiProof

open Makespan3.PhiProof in
theorem solution (w : ℝ) (hw : RootW w) (m : ℝ) (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) :
    1 + w/(1+w) ≤ 3/2 + m + (2*w - 1) / (2*w*(w*(1+w)) - m*(1+w)/(1-m)) *
      (1 - m - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m))) := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have hcub : 2*w^3 - w^2 + 2*w - 2 = 0 := hw
  have hm0 : 0 ≤ m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h1w : 0 < 1 + w := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 2*w*(w*(1+w))*(1-m) - m*(1+w) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    have : 2*w*(w*(1+w)) > 2 := by nlinarith
    nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 - m - w*(1+w))*(1-m) + (1/2 - w)*m*(1+w) := ⟨_, rfl⟩
  have hden : 2*w*(w*(1+w)) - m*(1+w)/(1-m) = N / (1 - m) := by
    rw [hN]; field_simp
  have hbr : 1 - m - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m)) = Q / (1 - m) := by
    rw [hQ]; field_simp
  rw [hden, hbr]
  have hterm : (2*w - 1) / (N / (1 - m)) * (Q / (1 - m)) = (2*w - 1) * Q / N := by
    field_simp
  rw [hterm]
  -- the polynomial identity
  obtain ⟨L, hL⟩ : ∃ L, L = (w + 1) * (2*w^4 + 3*w^3 - w^2 - 1 - m * (2*w^3 + 2*w^2 - w + 2)) :=
    ⟨_, rfl⟩
  have hG : ((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q = (m - (1 - w)) * L := by
    rw [hN, hQ, hL]
    linear_combination (-w^3 - 2*w^2 + 1) * hcub
  have hLpos : 0 ≤ L := by
    rw [hL]; exact mul_nonneg (by linarith) (inner_pos hw1 hw2 hm0 hm2).le
  have hGnn : 0 ≤ ((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q := by
    rw [hG]; exact mul_nonneg (by linarith) hLpos
  have hdiff : 3/2 + m + (2*w - 1) * Q / N - (1 + w/(1+w)) =
      (((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q) / ((1 + w) * N) := by
    field_simp; ring
  have : 0 ≤ (((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q) / ((1 + w) * N) :=
    div_nonneg hGnn (by positivity)
  linarith
