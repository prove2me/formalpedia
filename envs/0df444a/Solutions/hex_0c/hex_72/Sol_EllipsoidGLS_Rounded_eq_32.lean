-- Prove2me | solution 1 for EllipsoidGLS.Rounded.eq_32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:19:11.732645+00:00
-- url     : https://prove2.me/submissions/10e3fe77-e27f-4d85-ada3-f6036d43a3cf

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run
import Theorems.hex_67.hex_d8.Thm_EllipsoidGLS_Rounded_lemma_2_3
import Theorems.hex_8c.hex_d7.Thm_EllipsoidGLS_Rounded_vol_step
import Theorems.hex_d4.hex_f2.Thm_EllipsoidGLS_Rounded_volume_ellipsoidBall

open Matrix EllipsoidGLS.Rounded

theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (hε1 : ε ≤ 1)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    MeasureTheory.volume (Kk K c x feas N) ≤
        MeasureTheory.volume (LinearOptimization.ellipsoid (x N) (A N)) ∧
      MeasureTheory.volume (LinearOptimization.ellipsoid (x N) (A N)) ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / (4 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0)) ∧
      MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0)) =
        ENNReal.ofReal (R ^ n * unitBallVol n) := by
  refine ⟨?_, ?_, ?_⟩
  · exact MeasureTheory.measure_mono
      (lemma_2_3 hn K a₀ c r R ε hK hc hε hεr hR hε1 N hN x A feas a d hrun N le_rfl)
  · have hstep := vol_step hn K a₀ c r R ε hK hc hε hεr hR N hN x A feas a d hrun
    have key : ∀ k ≤ N, MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := hstep k (by omega)
        have h2 := ih (by omega)
        calc _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
              MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := h1
          _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
              (ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) *
                MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0))) := by
              gcongr
          _ = _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3
              push_cast
              ring
    exact key N le_rfl
  · obtain ⟨h0x, h0A, -⟩ := hrun
    have hRpos : 0 < R := by linarith
    have hE : LinearOptimization.ellipsoid (x 0) (A 0) = LinearOptimization.ellipsoidBall a₀ R := by
      rw [h0x, h0A]; rfl
    rw [hE]
    exact (volume_ellipsoidBall (by omega) a₀ R hRpos).2
