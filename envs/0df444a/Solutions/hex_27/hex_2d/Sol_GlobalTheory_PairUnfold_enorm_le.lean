-- Prove2me | solution 1 for GlobalTheory.PairUnfold.enorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:21:38.793272+00:00
-- url     : https://prove2.me/submissions/aa43836f-3cb9-4a0a-aa06-df5fcb1d0a4c

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_44.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfG
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PairUnfoldOfUnfold
import Theorems.hex_d7.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoG_amgm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PairUnfold
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PairUnfold
theorem _root_.solution {k : ℝ} (hk : 0 < k) (u g : ℂ) (w : ℝ≥0∞) :
    ‖u * (starRingEnd ℂ) g * (w.toReal : ℂ)‖ₑ ≤
      ENNReal.ofReal (‖u‖ ^ 2 / k) * w + ENNReal.ofReal k * (ENNReal.ofReal (‖g‖ ^ 2) * w) := by
  have h1 := OntoG.amgm (x := ‖u‖) (y := ‖g‖) hk
  have h2 : ‖u‖ * ‖g‖ ≤ ‖u‖ ^ 2 / k + k * ‖g‖ ^ 2 := by
    have : 0 ≤ ‖u‖ * ‖g‖ := by positivity
    linarith
  rw [← ofReal_norm_eq_enorm, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul hk.le, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) ENNReal.ofReal_toReal_le
end GlobalTheory.PairUnfold
