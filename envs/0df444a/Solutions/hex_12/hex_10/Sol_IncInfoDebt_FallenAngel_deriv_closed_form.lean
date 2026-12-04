-- Prove2me | solution 1 for IncInfoDebt.FallenAngel.deriv_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:29:54.04471+00:00
-- url     : https://prove2.me/submissions/4270aaa3-f347-47e6-8a8a-13c9412a8f14

import Mathlib
import Definitions.hex_08.hex_2e.Def_IncInfoDebt_FallenAngel_Model

open IncInfoDebt.FallenAngel

lemma incInfoDebt_gauss_hasDerivAt (k x n : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-k * (y - x - n) ^ 2))
      (Real.exp (-k * (0 - x - n) ^ 2) * (2 * k * (x + n))) 0 := by
  have h1 : HasDerivAt (fun y : ℝ => -k * (y - x - n) ^ 2) (2 * k * (x + n)) 0 := by
    have h0 : HasDerivAt (fun y : ℝ => y - x - n) 1 0 :=
      ((hasDerivAt_id' (0 : ℝ)).sub_const x).sub_const n
    have h2 := (h0.mul h0).const_mul (-k)
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
  exact h1.exp

theorem solution (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    HasDerivWithinAt (condDensity σ m L a)
      (2 / σ ^ 2 *
        (a / Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) *
          (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) /
            (N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
              Real.exp (-(2 * a * m / σ ^ 2)) *
                N ((-a + m * L) / Real.sqrt (σ ^ 2 * L))))))
      (Set.Ici 0) 0 := by
  obtain ⟨hσ, hL⟩ := hP
  set k : ℝ := 1 / (2 * σ ^ 2 * L) with hk
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) with hc
  set E : ℝ := Real.exp (-(2 * a * m / σ ^ 2)) with hE
  set G : ℝ := Real.exp (-k * (a + m * L) ^ 2) with hG
  have hS : survival σ m L a = N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
      E * N ((-a + m * L) / Real.sqrt (σ ^ 2 * L)) := by
    simp [survival, ha, hE]
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  -- the image exponential collapses onto the free one at y = 0
  have himg : E * Real.exp (-k * (0 - -a - m * L) ^ 2) = G := by
    rw [hE, hG, ← Real.exp_add]
    congr 1
    rw [hk]
    field_simp
    ring
  have hfree : Real.exp (-k * (0 - a - m * L) ^ 2) = G := by
    rw [hG]; congr 1; ring
  have hKfun : (fun y => killedKernel σ m L a y) = fun y =>
      c * Real.exp (-k * (y - a - m * L) ^ 2) -
        E * (c * Real.exp (-k * (y - -a - m * L) ^ 2)) := by
    funext y
    simp only [killedKernel, freeDensity, hk, hc, hE, neg_mul]
  have hK : HasDerivAt (fun y => killedKernel σ m L a y)
      (c * (Real.exp (-k * (0 - a - m * L) ^ 2) * (2 * k * (a + m * L))) -
        E * (c * (Real.exp (-k * (0 - -a - m * L) ^ 2) * (2 * k * (-a + m * L))))) 0 := by
    rw [hKfun]
    exact ((incInfoDebt_gauss_hasDerivAt k a (m * L)).const_mul c).sub
      (((incInfoDebt_gauss_hasDerivAt k (-a) (m * L)).const_mul c).const_mul E)
  have hK0 : killedKernel σ m L a 0 = 0 := by
    rw [show killedKernel σ m L a 0 = _ from congrFun hKfun 0]
    rw [hfree, ← mul_assoc, mul_comm E c, mul_assoc, himg]
    ring
  have hEq : Set.EqOn (condDensity σ m L a)
      (fun y => killedKernel σ m L a y / survival σ m L a) (Set.Ici 0) := by
    intro y hy
    simp only [condDensity, killedDensity]
    rcases (Set.mem_Ici.mp hy).lt_or_eq with h | h
    · simp [h, ha]
    · subst h; simp [hK0]
  have hmain := (hK.hasDerivWithinAt (s := Set.Ici 0)).div_const (survival σ m L a)
  refine (hmain.congr hEq (hEq (Set.mem_Ici.mpr le_rfl))).congr_deriv ?_
  rw [hS, hfree, ← mul_assoc E c, mul_comm E c, mul_assoc c E, ← mul_assoc E, himg]
  have hsq : Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) =
      Real.sqrt (2 * Real.pi * σ ^ 2 * L) * L := by
    rw [show 2 * Real.pi * σ ^ 2 * L ^ 3 = (2 * Real.pi * σ ^ 2 * L) * L ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  rw [hsq, hc, hk, hG]
  have hr : 0 < Real.sqrt (2 * Real.pi * σ ^ 2 * L) := by positivity
  field_simp
  ring
