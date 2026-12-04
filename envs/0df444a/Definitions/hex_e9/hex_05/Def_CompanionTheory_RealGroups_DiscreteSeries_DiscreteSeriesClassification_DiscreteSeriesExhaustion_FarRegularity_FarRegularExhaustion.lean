-- Prove2me | Definitions.hex_e9.hex_05.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_FarRegularExhaustion
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_FarRegularExhaustion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:18:10.649642+00:00
-- url     : https://prove2.me/theorems/e905ce78-a817-5a6d-8d92-d0ed65ac6ed8
-- title:
--   Far Regular Exhaustion
-- statement:
--   Definitions and structural lemmas for Far Regular Exhaustion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/FarRegularity/FarRegularExhaustion.lean

import Definitions.hex_d7.hex_b6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NumKG
import Definitions.hex_45.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VanKGOf
import Definitions.hex_d5.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG
import Definitions.hex_a6.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjUOfInjR
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Definitions.hex_62.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SubChar
import Definitions.hex_e4.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasApplyOfScalChar
import Definitions.hex_ed.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TotalBound
import Definitions.hex_27.hex_3d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DominantOfKHighest
import Definitions.hex_e3.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VNormSqRenum
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.RgExh.U
end CompanionTheory.RgExh.U


