-- Prove2me | solution 1 for GlobalTheory.TypeAsm.FibProof.line_e_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:56.484731+00:00
-- url     : https://prove2.me/submissions/483d5972-9fcd-428e-9f81-3953f28e1b9e

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulMemOfOne
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem solution (N : GlobalTheory.DegCnt.NF (HV D) D.R.rS) (a : Fin D.R.rS) :
    GlobalTheory.DegCnt.line (N.aa a) (N.F.e a.castSucc) ≤ N.P0 := by
  unfold GlobalTheory.DegCnt.NF.P0
  exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
    (le_iSup (fun b => GlobalTheory.DegCnt.line (N.aa b) (N.F.e b.castSucc)) a)))
