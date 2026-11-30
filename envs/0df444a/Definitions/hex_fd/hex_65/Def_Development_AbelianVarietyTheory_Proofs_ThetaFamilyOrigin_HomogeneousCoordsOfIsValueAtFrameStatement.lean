-- Prove2me | Definitions.hex_fd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:31:43.49522+00:00
-- url     : https://prove2.me/theorems/fd6517dd-0781-41f1-87b8-f62e6ac24ad9
-- title:
--   Homogeneous Coords Of Is Value At Frame Statement
-- statement:
--   Definitions and structural lemmas for Homogeneous Coords Of Is Value At Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/HomogeneousCoordsOfIsValueAtFrameStatement.lean

import Mathlib
import Definitions.hex_ee.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrame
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


