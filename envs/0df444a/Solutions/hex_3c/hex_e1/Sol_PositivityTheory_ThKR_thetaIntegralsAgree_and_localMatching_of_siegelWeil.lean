-- Prove2me | solution 1 for PositivityTheory.ThKR.thetaIntegralsAgree_and_localMatching_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:42:39.893073+00:00
-- url     : https://prove2.me/submissions/8d1aae06-d16f-498a-bf4d-6c78a09ee5fb

import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_06.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunTop
import Definitions.hex_29.hex_84.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ModSt2
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Definitions.hex_43.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_TheoremKOfMod
import Theorems.hex_69.hex_bc.Thm_PositivityTheory_ThKR_theoremK_head2_of_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKR
open PositivityTheory.Sph GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.ThKR
theorem _root_.solution (hM : PositivityTheory.Sph.ModSt) (_P : GlobalTheory.FunPr.Hypotheses₂) (h11 : GlobalTheory.ThK.Dbl.EisBL)
    (h12 : GlobalTheory.ThK.Dbl.SiegelWeilStd) : ThetaIntegralsAgree ∧ LocalMatching :=
  theoremK_head2_of_mod hM h11 h12
end PositivityTheory.ThKR
