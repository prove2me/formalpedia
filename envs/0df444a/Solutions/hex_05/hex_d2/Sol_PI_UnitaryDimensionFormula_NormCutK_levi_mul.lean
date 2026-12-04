-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:10:19.572263+00:00
-- url     : https://prove2.me/submissions/87341fd7-6875-4437-9116-0edd28a22010

import Mathlib
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Theorems.hex_d0.hex_c8.Thm_PI_UnitaryDimensionFormula_NormCutK_levi_coe
import Theorems.hex_af.hex_4d.Thm_PI_Mk_good_mul
import Theorems.hex_94.hex_b4.Thm_PI_UnitaryDimensionFormula_NormCutK_good_mul
import Theorems.hex_6c.hex_c5.Thm_PI_UnitaryDimensionFormula_NormCutK_leviM_mul_par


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {x y : X.B.I.Gf} (hx : Good X x) (hy : Good X y) : levi TR (x * y) = levi TR x * levi TR y := by
  funext v
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, levi_coe TR (good_mul X hx hy), levi_coe TR hx, levi_coe TR hy,
    leviM_mul_par TR hx.1 hy.1]
end PI.UnitaryDimensionFormula.NormCutK
