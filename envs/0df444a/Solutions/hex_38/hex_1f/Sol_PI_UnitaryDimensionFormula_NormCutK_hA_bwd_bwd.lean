-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.hA_bwd_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:30:10.914158+00:00
-- url     : https://prove2.me/submissions/3bc8169e-e14c-4070-9b2d-d040e0051bb9

import Mathlib
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left
import Theorems.hex_8d.hex_40.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_sigA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence Matrix
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution (l m : Fin D.R.k) : hA X.B.I (X.bwd l) (X.bwd m) = 0 := by
  rw [X.bwd_w l, X.bwd_w m, hA_smul_left, hA_smul_right, sigA_sigA, ← mul_assoc, X.ew_orth, zero_mul]
end PI.UnitaryDimensionFormula.NormCutK
