-- Prove2me | Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:30:06.579126+00:00
-- url     : https://prove2.me/theorems/f2a5e65f-bad6-42bc-bad2-0bb017d29e13
-- title:
--   Exists Level Theta Pt Of Polarised Iso Statement
-- statement:
--   Definitions and structural lemmas for Exists Level Theta Pt Of Polarised Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsLevelThetaPtOfPolarisedIsoStatement.lean

import Mathlib
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIso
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


