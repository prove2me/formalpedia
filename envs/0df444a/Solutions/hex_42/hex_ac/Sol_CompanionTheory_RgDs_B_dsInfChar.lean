-- Prove2me | solution 1 for CompanionTheory.RgDs.B.dsInfChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:00.906622+00:00
-- url     : https://prove2.me/submissions/e1c3ccb8-1d00-4fa4-953a-28c693898198

import Definitions.hex_48.hex_da.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_CoverExistsOf
import Definitions.hex_70.hex_36.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_ExplicitFunctionSquareIntegrable
import Definitions.hex_cc.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_KeyIdentityHolds
import Definitions.hex_a0.hex_93.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSpaceRealisationHolds
import Definitions.hex_fc.hex_c1.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InfinitesimalCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Theorems.hex_b0.hex_a9.Thm_P2M_CompanionTheory_RgDsInf_dsInfChar__4285bb32947d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.B
namespace CompanionTheory.RgDs.B
theorem _root_.solution : GlobalTheory.Dec.DSInfChar := CompanionTheory.RgDsInf.dsInfChar'
end CompanionTheory.RgDs.B
