-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CompatibleChartOperations.norm_of_star
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:24:49.495958+00:00
-- url     : https://prove2.me/submissions/2c63ed1a-a97b-4a33-8eec-a346f585dfb2

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdMaxInvLeProdMax
import Definitions.hex_be.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinor
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabel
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
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) (x : D.host.E) : Algebra.norm ℚ (star x) = Algebra.norm ℚ x := by
  have := Algebra.norm_eq_of_algEquiv ((starRingAut : D.host.E ≃+* D.host.E).toRatAlgEquiv) x
  simpa using this
