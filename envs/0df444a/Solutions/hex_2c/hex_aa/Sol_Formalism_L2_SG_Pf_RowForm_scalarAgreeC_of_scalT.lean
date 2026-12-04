-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.scalarAgreeC_of_scalT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:45:14.39083+00:00
-- url     : https://prove2.me/submissions/769c3d0f-06ef-4cf0-b018-a9e693b3a923

import Mathlib
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Theorems.hex_e0.hex_ff.Thm_Formalism_L2_SG_Pf_RowForm_scalarAgreeRatC_of_scalT
import Theorems.hex_13.hex_a7.Thm_Formalism_L2_SG_Pf_RowForm_scalarAgreeC_of_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (κ : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hS : ScalTC X Y u u' κ) : ScalarAgreeC X Y u u' κ :=
  scalarAgreeC_of_rat X Y u u' κ (scalarAgreeRatC_of_scalT X Y u u' κ hS)
end Formalism.L2.SG.Pf.RowForm
