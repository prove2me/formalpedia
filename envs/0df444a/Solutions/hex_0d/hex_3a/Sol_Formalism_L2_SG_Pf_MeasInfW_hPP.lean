-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.hPP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:59:53.231198+00:00
-- url     : https://prove2.me/submissions/94245cc0-51dd-4f98-8451-27b646c6bd2e

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (v : InfinitePlace I.F) : I.P v * (I.P v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (I.P_unit v))
end Formalism.L2.SG.Pf.MeasInfW
