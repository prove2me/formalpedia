-- Prove2me | Definitions.hex_d3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LeValuationOddLevelThetaConstantIntegralExpansioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_LeValuationOddLevelThetaConstantIntegralExpansioStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:40.815115+00:00
-- url     : https://prove2.me/theorems/d345d0ab-d59e-559f-87f0-04c1f8c5008b
-- title:
--   Le Valuation Odd Level Theta Constant Integral Expansio Statement
-- statement:
--   Definitions and structural lemmas for Le Valuation Odd Level Theta Constant Integral Expansio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/LeValuationOddLevelThetaConstantIntegralExpansioStatement.lean

import Mathlib
import Definitions.hex_af.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LeValuationOddLevelThetaConstantIntegralExpansio
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


