-- Prove2me | Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:33:26.115485+00:00
-- url     : https://prove2.me/theorems/ca0e24b8-322c-5cb3-83db-47211ea634ea
-- title:
--   Exists Countable Flag Space Atlas Statement
-- statement:
--   Definitions and structural lemmas for Exists Countable Flag Space Atlas Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsCountableFlagSpaceAtlasStatement.lean

import Mathlib
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlas
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FlagChartsCoverFramedFieldPoints
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix


