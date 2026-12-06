-- Prove2me | solution 1 for GlobalTheory.FinitePlaceMassFactors.finprod_wt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:08:51.576593+00:00
-- url     : https://prove2.me/submissions/929712f2-8a46-4165-9d80-0500818586cd

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusLocalDataProductLocalWeightsStatement
import Definitions.hex_56.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMassStatement
import Definitions.hex_6d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericGenericTermsClosedUnderLocalUnitaryStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_85.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeWeightTermDatumPosStatement
import Definitions.hex_ce.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatchedFamilyMassLawBaseSituation
import Theorems.hex_f1.hex_16.Thm_GlobalTheory_FinitePlaceMassFactors_wt_self
import Theorems.hex_4a.hex_82.Thm_Formalism_MainNotions_wt_self
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_NonGenericLocalCheck_wt_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt Formalism.L2.SG.NGData Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinitePlaceMassFactors
namespace GlobalTheory.FinitePlaceMassFactors
theorem _root_.solution {D : D7} {Z : LocDat D} {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS}
    (P : Finset (PlF D)) (d0 d : Dat Z FP) (h : ∀ p, p ∉ P → d p = d0 p) :
    ∏ᶠ p, LocNG.Datum.wt (d0 p) (d p) = ∏ p ∈ P, LocNG.Datum.wt (d0 p) (d p) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
  by_contra hP
  apply hp
  show LocNG.Datum.wt (d0 p) (d p) = 1
  rw [h p hP, wt_self]
end GlobalTheory.FinitePlaceMassFactors
