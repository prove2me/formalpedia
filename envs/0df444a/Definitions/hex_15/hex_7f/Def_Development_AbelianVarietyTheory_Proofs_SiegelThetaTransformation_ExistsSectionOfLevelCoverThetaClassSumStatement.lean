-- Prove2me | Definitions.hex_15.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOfLevelCoverThetaClassSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOfLevelCoverThetaClassSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:29:21.919721+00:00
-- url     : https://prove2.me/theorems/157fb061-2714-590b-8fb8-608479dbc6f9
-- title:
--   Exists Section Of Level Cover Theta Class Sum Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Of Level Cover Theta Class Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSectionOfLevelCoverThetaClassSumStatement.lean

import Mathlib
import Definitions.hex_ec.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOfLevelCoverThetaClassSum
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical


