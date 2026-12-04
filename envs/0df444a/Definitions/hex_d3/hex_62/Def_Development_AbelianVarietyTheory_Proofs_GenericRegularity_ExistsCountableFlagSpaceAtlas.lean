-- Prove2me | Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlas
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:22:21.807565+00:00
-- url     : https://prove2.me/theorems/d3628eb8-8616-5df6-b2ef-a1027b6bdc0a
-- title:
--   Exists Countable Flag Space Atlas
-- statement:
--   Definitions and structural lemmas for Exists Countable Flag Space Atlas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsCountableFlagSpaceAtlas.lean

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FlagChartsCoverFramedFieldPoints
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
end GlobalTheory.Reg


