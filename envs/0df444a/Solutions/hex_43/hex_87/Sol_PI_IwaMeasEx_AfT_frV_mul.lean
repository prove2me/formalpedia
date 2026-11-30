-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.frV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:00.258346+00:00
-- url     : https://prove2.me/submissions/ccaf6445-4763-4e98-aa80-08f164eeee81

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_16.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ContinuousProjFInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.WittLeviSubgroups
variable (I : AutInst)
variable {I} {J : ℕ} (Fr : WittFrame I J)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution (v : InfinitePlace I.F) : Fr.frV v * frVi Fr v = 1 := by
  have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
  rw [frVi, WittFrame.frV, Matrix.mul_assoc, ← Matrix.mul_assoc ((Fr.B : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v)),
    ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.nonsing_inv_mul _ hP]
end PI.IwaMeasEx.AfT
