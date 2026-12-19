-- Prove2me | Definitions.hex_1f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ServedPlaceLevelsClassesComparisonMaps
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ServedPlaceLevelsClassesComparisonMaps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T08:20:34.199783+00:00
-- url     : https://prove2.me/theorems/1fa793ca-1547-5398-a562-6457d57dab71
-- title:
--   Served Place Levels Classes Comparison Maps
-- statement:
--   Definitions and structural lemmas for Served Place Levels Classes Comparison Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ServedPlaceLevelsClassesComparisonMaps.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_9a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceIdempotentCmEmbeddingCompat
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsStandardChainDataStatement
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComparisonDataStepsNonReferenceTupleStatement
import Definitions.hex_c9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComparisonDataStepsUpToRankStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Top.KerOne
end GlobalTheory.Mem.Top.KerOne


