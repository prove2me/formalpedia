-- Prove2me | solution 1 for Formalism.MainNotions.DIV.inputs_remaining_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:10:18.81344+00:00
-- url     : https://prove2.me/submissions/466d96c2-f1d9-4115-b593-cf62ba5a9ea0

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_78.hex_f4.Thm_ConditionalKappaBounds_G2_geometric_generic_of_layer_two
import Theorems.hex_6b.hex_59.Thm_Formalism_MainNotions_DIV_GeometricGenericity_geometric_generic_of_layer_two
import Theorems.hex_33.hex_70.Thm_Formalism_MainNotions_DIV_RankInputBounds_rank_input_holds
import Theorems.hex_80.hex_cd.Thm_Formalism_MainNotions_IsotypicCorollary_goodPartRank_of_corollary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : ThetaNormsAndLinks.Loc8 X)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd : ℝ) (P : ParameterChoice' D L) (hC6 : 6 ≤ CRd)
    (TN : Formalism.L2.NExpTied D) (h4 : IsotypicCorollary.Stmt D)
    (aI : ThetaNormsAndLinks.admissible_unitary_of_inputs D X Z) (aQ : ThetaNormsAndLinks.SandwichExists D X) (aGG : ThetaNormsAndLinks.MirabolicIndexCond D) (aR : ThetaNormsAndLinks.admR D nch) (aBad : ThetaNormsAndLinks.BadRowShareBound D L nch)
    (aGst : ThetaNormsAndLinks.SupLatticeGroupStable D) (aSp : ThetaNormsAndLinks.SupSpansPsiPart D) (aSg : ThetaNormsAndLinks.AdditiveCharacterIntegrality D X) (aSr : ThetaNormsAndLinks.ScalingIntegrality D X) (aSo : ThetaNormsAndLinks.CrudeIntegrality D X)
    (aSe : ThetaNormsAndLinks.ThetaLevelPrimeIntegrality D X) (aT4 : ThetaNormsAndLinks.admT4 D X) (aNN : ThetaNormsAndLinks.NormDecompositionCond D X Z) (aK : ThetaNormsAndLinks.ThetaKGroupStable D X Z) (aD : ThetaNormsAndLinks.ThetaKEquivariantData D X Z)
    (aW : ThetaNormsAndLinks.WeightGeneratorsInLattice D X) (aRc : ThetaNormsAndLinks.RunColumnChoices D X) (aRn : ThetaNormsAndLinks.ScalarSizeConditions D L X H C2 A2 CR CT CRd) (aR4 : ThetaNormsAndLinks.FurtherSizeConditions D L X H C2 A2 CR)
    (aRs : ThetaNormsAndLinks.GlobalScalarBounds D L X H) (aRd : ThetaNormsAndLinks.RegularityOffTypePrimes D L X H) :
    ThetaNormLinkHypotheses D L X Z H C2 A2 CR CT CRd :=
  ⟨aI, aQ, RankInputBounds.rank_input_holds D L P X CRd hC6, aGG,
    ⟨aR, GeometricGenericity.geometric_generic_of_layer_two D L P TN, aBad, IsotypicCorollary.goodPartRank_of_corollary D h4 nch, aGst⟩, aSp, ⟨aSg, aSr, aSo, aSe⟩,
    ⟨aT4, aNN, aK, aD, aW⟩, ⟨aRc, aRn, aR4, aRs, aRd⟩⟩
end Formalism.MainNotions.DIV
