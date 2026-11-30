-- Prove2me | Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:39.912034+00:00
-- url     : https://prove2.me/theorems/0c4eb028-2073-58c2-93ca-9fd0021b2500
-- title:
--   Is Closed Immersion Of Span Line Power Sections Statement
-- statement:
--   Definitions and structural lemmas for Is Closed Immersion Of Span Line Power Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsClosedImmersionOfSpanLinePowerSectionsStatement.lean

import Mathlib
import Definitions.hex_95.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSections
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory


