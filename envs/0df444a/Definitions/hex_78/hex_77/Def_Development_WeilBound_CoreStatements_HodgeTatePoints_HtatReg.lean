-- Prove2me | Definitions.hex_78.hex_77.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatReg
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_HtatReg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:14:39.490977+00:00
-- url     : https://prove2.me/theorems/787768d6-e406-5a70-82a3-eb1aa7d53928
-- title:
--   Htat Reg
-- statement:
--   Definitions and structural lemmas for Htat Reg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatReg.lean

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_81.hex_33.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenRing
import Definitions.hex_10.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
end PositivityTheory.HtPt.Htat


