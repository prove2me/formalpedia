-- Prove2me | solution 1 for RMT.symmetric_net_tail_prefactor_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:25.879146+00:00
-- url     : https://prove2.me/submissions/1a343fb7-7f8e-45c6-a2e3-38956fa7eaa5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_a9.hex_e8.Thm_RMT_seventeen_pow_le_exp_seventeen_mul
import Theorems.hex_bb.hex_d8.Thm_RMT_cast_add_sq_le_sq_sqrt_add
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    2 * 17 ^ n *
        exp (-(32 * K * (√(n : ℝ) + t)) ^ 2 / (32 * K ^ 2)) ≤
      4 * exp (-(t ^ 2)) := by
  let S : ℝ := √(n : ℝ) + t
  have hKsq : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  have hexponent :
      -(32 * K * S) ^ 2 / (32 * K ^ 2) = -(32 * S ^ 2) := by
    field_simp [hKsq]
  have hSsq : (n : ℝ) + t ^ 2 ≤ S ^ 2 := by
    simpa [S] using cast_add_sq_le_sq_sqrt_add (n := n) (t := t) ht.le
  have harg : 17 * (n : ℝ) - 32 * S ^ 2 ≤ -(t ^ 2) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hnet :
      (17 : ℝ) ^ n * exp (-(32 * S ^ 2)) ≤ exp (-(t ^ 2)) := by
    calc
      (17 : ℝ) ^ n * exp (-(32 * S ^ 2))
          ≤ exp (17 * (n : ℝ)) * exp (-(32 * S ^ 2)) := by
            exact mul_le_mul_of_nonneg_right
              (seventeen_pow_le_exp_seventeen_mul n) (le_of_lt (exp_pos _))
      _ = exp (17 * (n : ℝ) - 32 * S ^ 2) := by
            rw [← exp_add]
            ring_nf
      _ ≤ exp (-(t ^ 2)) := exp_le_exp.mpr harg
  calc
    2 * 17 ^ n * exp (-(32 * K * (√(n : ℝ) + t)) ^ 2 / (32 * K ^ 2))
        = 2 * ((17 : ℝ) ^ n * exp (-(32 * S ^ 2))) := by
          rw [hexponent]
          ring
    _ ≤ 2 * exp (-(t ^ 2)) :=
          mul_le_mul_of_nonneg_left hnet (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ 4 * exp (-(t ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
            (le_of_lt (exp_pos _))
end RMT
