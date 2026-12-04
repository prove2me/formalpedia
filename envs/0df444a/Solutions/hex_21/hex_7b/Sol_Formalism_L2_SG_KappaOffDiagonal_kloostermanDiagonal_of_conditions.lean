-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:54.106234+00:00
-- url     : https://prove2.me/submissions/c8292d89-56aa-4c35-9ded-85e45c55bf7f

import Mathlib
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ad.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GrowthOfBasic
import Definitions.hex_dc.hex_6e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDimensionFormula
import Definitions.hex_12.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfConditions
import Theorems.hex_27.hex_ed.Thm_Formalism_L2_SG_KappaOffDiagonal_corankPosC_holds
import Theorems.hex_51.hex_f9.Thm_Formalism_L2_SG_KappaOffDiagonal_pairsDegree_of_conditions
import Theorems.hex_2b.hex_4f.Thm_Formalism_FourierDecayAlt_P_equal_index
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_pair_split_alt
import Theorems.hex_bd.hex_43.Thm_Formalism_FourierDecayAlt_P_price_of_index
import Theorems.hex_db.hex_34.Thm_Formalism_FourierDecayAlt_P_subfamilyAlt
import Theorems.hex_70.hex_75.Thm_Formalism_L2_SG_Closed_TermsGGBound_holds
import Theorems.hex_ff.hex_b6.Thm_Formalism_L2_SG_RowsConc_kppDiagC_of_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hFold : FoldOKC) (hOI : OOIntAllC) (hIV : IrrVecC) (hJP : JPosC) (hTy : TypeC) (hDl : DelC)
    (hDim : DimFormC) (hN : Formalism.L2.SG.RowsConc.NormExpDegC) : Formalism.L2.SG.RowsConc.KppDiagC :=
  Formalism.L2.SG.RowsConc.kppDiagC_of_cut Formalism.FourierDecayAlt.P.price_of_index Formalism.FourierDecayAlt.P.equal_index
    Formalism.FourierDecayAlt.P.pair_split_alt Formalism.FourierDecayAlt.P.subfamilyAlt Formalism.L2.SG.Closed.TermsGGBound_holds corankPosC_holds hN
    (pairsDegree_of_conditions hFold hOI hIV hJP hTy hDl hDim)
end Formalism.L2.SG.KappaOffDiagonal
