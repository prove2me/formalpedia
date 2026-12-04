-- Prove2me | solution 1 for Formalism.L2.SG.IntegralApproximation.factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:13.54542+00:00
-- url     : https://prove2.me/submissions/fedb1beb-e319-4e6a-95dd-0a4d4a2d4975

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
namespace Formalism.L2.SG.IntegralApproximation
theorem _root_.solution {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.exp (-(2 * |t|)) ≤ 1 - t ∧ 1 - t ≤ Real.exp (2 * |t|) := by
  have ha := abs_nonneg t
  constructor
  · have hpos : 0 < 1 - |t| := by linarith
    have hinv : (1 - |t|)⁻¹ ≤ 1 + 2 * |t| := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    have hlog : -(2 * |t|) ≤ Real.log (1 - |t|) := by
      have := Real.one_sub_inv_le_log_of_pos hpos
      linarith
    calc Real.exp (-(2 * |t|)) ≤ Real.exp (Real.log (1 - |t|)) := Real.exp_le_exp.2 hlog
      _ = 1 - |t| := Real.exp_log hpos
      _ ≤ 1 - t := by linarith [le_abs_self t]
  · have := Real.add_one_le_exp (2 * |t|)
    linarith [neg_abs_le t]
end Formalism.L2.SG.IntegralApproximation
