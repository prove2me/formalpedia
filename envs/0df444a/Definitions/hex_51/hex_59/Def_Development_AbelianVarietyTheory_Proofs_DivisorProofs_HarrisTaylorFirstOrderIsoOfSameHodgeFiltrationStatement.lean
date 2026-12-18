-- Prove2me | Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltrationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltrationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:00:25.205806+00:00
-- url     : https://prove2.me/theorems/51597697-bd96-5c1a-9a02-9ae89fbb5efb
-- title:
--   Harris Taylor First Order Iso Of Same Hodge Filtration Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor First Order Iso Of Same Hodge Filtration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFirstOrderIsoOfSameHodgeFiltrationStatement.lean

import Mathlib
import Definitions.hex_4a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltration
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


