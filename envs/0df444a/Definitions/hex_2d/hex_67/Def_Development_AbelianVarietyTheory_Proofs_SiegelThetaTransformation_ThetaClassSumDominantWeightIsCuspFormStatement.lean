-- Prove2me | Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspFormStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:22.238613+00:00
-- url     : https://prove2.me/theorems/2d6776eb-6729-5af0-b1c4-9412877f89af
-- title:
--   Theta Class Sum Dominant Weight Is Cusp Form Statement
-- statement:
--   Definitions and structural lemmas for Theta Class Sum Dominant Weight Is Cusp Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaClassSumDominantWeightIsCuspFormStatement.lean

import Mathlib
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspForm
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


