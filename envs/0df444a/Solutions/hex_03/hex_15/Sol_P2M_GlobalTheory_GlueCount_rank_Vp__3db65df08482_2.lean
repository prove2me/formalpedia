-- Prove2me | solution 2 for P2M_GlobalTheory_GlueCount_rank_Vp__3db65df08482
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:10:17.099992+00:00
-- url     : https://prove2.me/submissions/a9a7e9c0-c900-4932-a5b7-be8a626f3b52

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatum
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumTransversalEqTsumOrbitQuotientGeneral
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesHermitianTermsStatement
import Definitions.hex_5c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumInvStabilizerEqTsumMulFiberStatement
import Definitions.hex_43.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesLocalDataUnimodularStatement
import Definitions.hex_bb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalLatticesCountEqProdLocalCountsBadPlacesStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumRationalClassesEqProdLocalSumsStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryFixingSpanPreservesGluedLatticesStatement
import Definitions.hex_b8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalDataStatement
import Definitions.hex_b9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocal
import Theorems.hex_0e.hex_60.Thm_GlobalTheory_Unfold_GenLoc_rank_loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlueCount
theorem _root_.solution (D : D7) (p : PlF D) : Module.finrank (D.s.atP p).Ep (Vp D p) = D.R.k + 2 * D.R.rS + 1 := by
  first
  | exact (GlobalTheory.Unfold.GenLoc.rank_loc p)
  | (intros; exact (GlobalTheory.Unfold.GenLoc.rank_loc p))
  | (apply GlobalTheory.Unfold.GenLoc.rank_loc <;> first | assumption | infer_instance)
