-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.Zfix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:44:52.521155+00:00
-- url     : https://prove2.me/submissions/954561bf-2e70-4d99-9c17-359e63c35461

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_43.hex_a1.Thm_PI_UnitaryDimensionFormula_FrameX_tmul_int
import Theorems.hex_fd.hex_ca.Thm_PI_UnitaryDimensionFormula_FrameX_one_sub_idempotent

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
variable {D : D7} (X : HidaSetting D)
variable {X}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (hc : c ∈ IntAf X.B.I.F X.B.I.E) (h : ZMod' X.B.I X.B.g (E1 X e * c)) : ZMod' X.B.I X.B.g c := by
  obtain ⟨t, ht, he1⟩ := hE.2.2.1
  have hs := one_sub_idempotent X he1
  have e2 : c = E1 X e * c + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (((1 : X.B.I.E) ⊗ₜ[X.B.I.F] t) * c) := by
    linear_combination c * hs
  rw [e2]
  exact Z_add X.B.I X.B.g h ⟨_, mul_mem (tmul_int X ht) hc, rfl⟩
end PI.UnitaryDimensionFormula.FrameX
