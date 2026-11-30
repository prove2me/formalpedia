-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.TuranPowerSumBounds.lb_part
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:28:31.719618+00:00
-- url     : https://prove2.me/submissions/bec32ac6-132d-44d7-a5f6-eff344bf67e7

import Definitions.hex_68.hex_61.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_TwentyFiveMulSmallConstant
import Definitions.hex_e3.hex_4f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_UbTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions Formalism.HermitianLattices.Ext.PrimesInProgressions.TuranPowerSumBounds
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions.TuranPowerSumBounds
theorem _root_.solution (a : ℕ) (D : ℝ) (m n j : ℕ) (T : ℝ) (hmj : m ≤ j)
    (hanD : (a : ℝ) * n * D ≤ a * D / eps a ^ 2 + j)
    (hT : Real.exp (-((a : ℝ) * m) - a * n * D) ≤ T) :
    1 / (E0 a D * (rr a / 8) ^ j) ≤ (1 / 2) ^ j * T := by
  have hR : rr a / 8 = 2 * Real.exp ((a : ℝ) + 1) := by unfold rr; ring
  have hm' : (m : ℝ) ≤ j := by exact_mod_cast hmj
  have ham : (a : ℝ) * m ≤ a * j := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg a)
  have key : Real.exp (-((a : ℝ) * D / eps a ^ 2) - ((a : ℝ) + 1) * j)
      ≤ Real.exp (-((a : ℝ) * m) - a * n * D) := by
    apply Real.exp_le_exp.mpr
    linarith
  have heq : 1 / (E0 a D * (rr a / 8) ^ j)
      = (1 / 2) ^ j * Real.exp (-((a : ℝ) * D / eps a ^ 2) - ((a : ℝ) + 1) * j) := by
    rw [hR, E0, mul_pow, Real.exp_sub, Real.exp_neg, mul_comm ((a : ℝ) + 1) (j : ℝ),
      Real.exp_nat_mul]
    rw [one_div (2 : ℝ)]
    first
    | ring1
    | (field_simp; done)
    | (field_simp; ring1)
    | (field_simp; rw [← mul_pow]; norm_num)
  rw [heq]
  exact (mul_le_mul_of_nonneg_left key (by positivity)).trans
    (mul_le_mul_of_nonneg_left hT (by positivity))
end Formalism.HermitianLattices.Ext.PrimesInProgressions.TuranPowerSumBounds
