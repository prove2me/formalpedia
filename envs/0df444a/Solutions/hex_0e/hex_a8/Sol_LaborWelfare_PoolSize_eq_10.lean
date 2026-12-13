-- Prove2me | solution 1 for LaborWelfare.PoolSize.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:33:24.791079+00:00
-- url     : https://prove2.me/submissions/b4ce2193-368e-4255-9eb8-eaf168d49fb2

import Mathlib
import Definitions.hex_5e.hex_45.Def_LaborWelfare_PoolSize_Setting

open MeasureTheory Filter Topology LaborWelfare.PoolSize in
theorem solution (M : Model) (hM : M.Std) (N : ℝ) (hN : 0 < N) (o : Outcome) (hw : 0 ≤ o.w)
    (ho : IsMarketEq M N o.p o.w o.D o.S) :
    laborWelfare M N o = N * Einv M / 4 * effWage o ^ 2 ∧
      laborWelfare M N o = o.S ^ 2 / (N * Einv M) := by
  obtain ⟨hD, hS, _, hSq, _⟩ := ho
  have hpos : 0 < o.w * o.D * N * Einv M / 2 := by
    by_contra hc
    rw [not_lt] at hc
    rw [Real.sqrt_eq_zero_of_nonpos hc] at hSq
    linarith
  have hE : 0 < Einv M := by
    by_contra hc
    rw [not_lt] at hc
    have : o.w * o.D * N * Einv M ≤ 0 := by
      have h1 : 0 ≤ o.w * o.D * N := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos h1 hc
    linarith
  have hsq : o.S ^ 2 = o.w * o.D * N * Einv M / 2 := by
    rw [hSq, Real.sq_sqrt hpos.le]
  have key : laborWelfare M N o = N * Einv M / 4 * effWage o ^ 2 := by
    unfold laborWelfare
    have : (fun a => effWage o * xstar o.w o.D o.S a - a * (xstar o.w o.D o.S a) ^ 2)
        = fun a => (effWage o ^ 2 / 4) * a⁻¹ := by
      funext a
      unfold effWage xstar
      by_cases ha : a = 0
      · subst ha; simp
      · field_simp
        ring
    rw [this, integral_const_mul]
    unfold Einv
    ring
  refine ⟨key, ?_⟩
  rw [key]
  unfold effWage
  have hNE : N * Einv M ≠ 0 := by positivity
  have hw' : o.w * o.D = 2 * o.S ^ 2 / (N * Einv M) := by
    rw [hsq]; field_simp
  rw [div_pow, hw']
  field_simp
  ring
