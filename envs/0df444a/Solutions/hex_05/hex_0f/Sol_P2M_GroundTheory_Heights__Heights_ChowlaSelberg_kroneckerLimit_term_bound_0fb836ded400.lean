-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_term_bound_0fb836ded400
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:07.653583+00:00
-- url     : https://prove2.me/submissions/943fd882-456d-499c-a487-11b657ab77a7

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
import Theorems.hex_c5.hex_83.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_rpow_neg_le_d94f18399022

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology Set
open scoped Real UpperHalfPlane ModularForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (hI : PowerIntegral.Statement) (hT : ShiftedSumIntegral.Statement)
    {y : ℝ} (hy : 0 < y) (x : ℝ) (m : ℕ) {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    ‖y ^ s * ((∑' n : ℤ, (((n : ℝ) + (m + 1) * x) ^ 2 + ((m + 1) * y) ^ 2) ^ (-s)) -
        √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * ((m + 1) * y) ^ (1 - 2 * s))‖ ≤
      (y ^ (-1 : ℝ) + y ^ (-2 : ℝ)) * ((m : ℝ) + 1) ^ (-2 : ℝ) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hA : 0 < ((m : ℝ) + 1) * y := by positivity
  have hb := (hT _ ((m + 1) * x) s hA (by linarith)).2
  rw [hI _ s hA (by linarith)] at hb
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy s)]
  calc y ^ s * |_| ≤ y ^ s * (((m : ℝ) + 1) * y) ^ (-2 * s) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hy.le _)
    _ = ((m : ℝ) + 1) ^ (-2 * s) * y ^ (-s) := by
        rw [Real.mul_rpow hm.le hy.le, show -s = s + -2 * s by ring, Real.rpow_add hy]; ring
    _ ≤ ((m : ℝ) + 1) ^ (-2 : ℝ) * (y ^ (-1 : ℝ) + y ^ (-2 : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le
            (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by linarith))
          (kroneckerLimit_rpow_neg_le hy h1.le h2.le)
          (Real.rpow_nonneg hy.le _)
          (Real.rpow_nonneg hm.le _)
    _ = _ := by ring
end GroundTheory.Heights₂.Heights.ChowlaSelberg
