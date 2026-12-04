-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.eps_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:37:42.372226+00:00
-- url     : https://prove2.me/submissions/b6b7ff28-1dd0-487b-9332-992f793a5924

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_48.hex_de.Thm_PI_UnitaryDimensionFormula_FrameX_idempotent_mul_self
import Theorems.hex_0c.hex_0a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.UnitaryDimensionFormula
variable {D : D7} {X : HidaSetting D}
variable {e : Af X.B.I.F}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution (he : e * e = e) : epsX X e * epsX X e = epsX X e := by
  rw [eps_eq]
  have h1 := idempotent_mul_self X he
  have h2 := X.ew_idem
  linear_combination (X.ew * X.ew) * h1 + E1 X e * h2
end PI.UnitaryDimensionFormula.FrameX
