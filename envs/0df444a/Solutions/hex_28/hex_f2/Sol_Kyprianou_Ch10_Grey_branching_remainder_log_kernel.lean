-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_remainder_log_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:47:27.303211+00:00
-- url     : https://prove2.me/submissions/dcc6fe12-76f7-4e3e-b68e-7c6bb1eae1fa

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_39.hex_99.Thm_Kyprianou_Ch10_Grey_branching_remainder_tonelli
import Theorems.hex_6b.hex_0e.Thm_Kyprianou_Ch10_Grey_log_moment_kernel_scaling
import Theorems.hex_d2.hex_a2.Thm_Kyprianou_Ch10_Grey_log_moment_inner_kernel_bounds

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) =
      ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
        ∫⁻ z : Time, (z : Mass) * ENNReal.ofReal
          (∫ r in Ioc (0 : ℝ) ((θ : ℝ)*(z : ℝ)),
            (Real.exp (-r) - 1 + r) / r^2 ∂volume) ∂T.jumps := by
  open Kyprianou.Ch10.Grey in
  rw [branching_remainder_tonelli T hk hM ρ hr θ]
  congr 1
  apply lintegral_congr
  intro z
  rw [Kyprianou.Ch10.Grey.log_moment_kernel_scaling (θ : ℝ) (z : ℝ) z.coe_nonneg,
    (Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds ((θ : ℝ)*(z : ℝ))
      (mul_nonneg θ.coe_nonneg z.coe_nonneg)).2.2.1,ENNReal.ofReal_coe_nnreal]
