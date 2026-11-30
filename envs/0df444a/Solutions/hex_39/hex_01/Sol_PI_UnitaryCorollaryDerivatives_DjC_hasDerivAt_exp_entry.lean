-- Prove2me | solution 1 for PI.UnitaryCorollaryDerivatives.DjC.hasDerivAt_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T10:39:05.420788+00:00
-- url     : https://prove2.me/submissions/fcf1b865-feb2-4fc0-8797-7274b3b25708

import Definitions.hex_e6.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStar
import Definitions.hex_7d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumEqSumCompEmbedding
import Definitions.hex_da.hex_d4.Def_Lemmata_B110_ExistsMoved
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.UnitaryCorollaryDerivatives PI.UnitaryCorollaryDerivatives.DjC
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Operator
namespace PI.UnitaryCorollaryDerivatives.DjC
theorem _root_.solution (X : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) i j) (X i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
end PI.UnitaryCorollaryDerivatives.DjC
