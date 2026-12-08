-- Prove2me | solution 3 for Formalism.L2.SG.Pf.MeasInfW.continuous_uMat_at
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:39.977785+00:00
-- url     : https://prove2.me/submissions/fce6412d-5840-451e-b96c-e8ab0ace472f

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
theorem solution (I : AutInst) (v : InfinitePlace I.F) :
    Continuous fun s : I.Ginf => uMat (s v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold I.Ginf; try unfold uMat; first | fun_prop | continuity | measurability | simp_all | aesop)
