-- Prove2me | solution 1 for GJKKL.Main.Regime.a_mu_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:21:57.68855+00:00
-- url     : https://prove2.me/submissions/89560937-68a7-43f7-ac2c-d4bdc5f070e3

module
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
public import Definitions.hex_64.hex_18.Def_GJKKL_Trajectory_Functions
public import Definitions.hex_e4.hex_61.Def_GJKKL_Greedy_VertexCount
public import Definitions.hex_3c.hex_19.Def_GJKKL_Main_Parameters
public import Theorems.hex_ef.hex_6c.Thm_GJKKL_Main_Regime_k_ge
public import Theorems.hex_00.hex_fa.Thm_GJKKL_Main_Regime_k_pos
public import Theorems.hex_a4.hex_5f.Thm_GJKKL_Main_Regime_sq_le_k4
public import Theorems.hex_b8.hex_15.Thm_GJKKL_Main_Regime_mu_pos
public import Theorems.hex_cd.hex_3d.Thm_P2M_GJKKL_Main_Regime_d__mu_c9b4f7c228e3
public import Theorems.hex_ff.hex_8d.Thm_GJKKL_Main_Regime_half_le
public import Theorems.hex_fa.hex_c7.Thm_GJKKL_TrackHyp_k_pos


set_option autoImplicit true
@[expose] public section
public section
open GJKKL GJKKL.Main
open Finset Real Pseudorandom GJKKL.Trajectory
open GJKKL.Main.Regime
variable {k : ℕ} {ε d : ℝ} (R : Regime k ε d)
include R
variable {n : ℝ} (hn : ((k : ℝ) - 1) * d ^ ε / 2 ≤ n)
include hn
namespace GJKKL.Main.Regime
theorem _root_.solution : 16 * (k : ℝ) ≤ n / k * d ^ (-(ε ^ 3)) := by
  have hk := R.k_ge
  rw [div_mul_eq_mul_div, le_div_iff₀ R.k_pos]
  have h3 : ((k : ℝ) - 1) * d ^ ε / 2 * d ^ (-(ε ^ 3)) ≤ n * d ^ (-(ε ^ 3)) :=
    mul_le_mul_of_nonneg_right hn R.mu_pos.le
  have h4 : ((k : ℝ) - 1) * d ^ ε / 2 * d ^ (-(ε ^ 3)) = ((k : ℝ) - 1) / 2 * d ^ (ε - ε ^ 3) := by
    rw [← R.dε_mu]; ring
  have h2 : 19200 * (k : ℝ) ^ 4 ≤ d ^ (ε - ε ^ 3) := R.h2.trans R.half_le
  have h5 : 1 / 2 * (19200 * (k : ℝ) ^ 4) ≤ ((k : ℝ) - 1) / 2 * d ^ (ε - ε ^ 3) :=
    mul_le_mul (by linarith) h2 (by positivity) (by linarith)
  have h6 : 16 * (k : ℝ) * k ≤ 1 / 2 * (19200 * (k : ℝ) ^ 4) := by
    have := R.sq_le_k4
    nlinarith
  linarith
end GJKKL.Main.Regime
