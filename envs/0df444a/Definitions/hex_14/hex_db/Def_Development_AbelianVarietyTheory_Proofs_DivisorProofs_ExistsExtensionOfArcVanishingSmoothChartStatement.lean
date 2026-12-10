-- Prove2me | Definitions.hex_14.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfArcVanishingSmoothChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfArcVanishingSmoothChartStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T04:54:45.692412+00:00
-- url     : https://prove2.me/theorems/14db2a71-30bb-541f-b550-0828cbf7ff71
-- title:
--   Exists Extension Of Arc Vanishing Smooth Chart Statement
-- statement:
--   Definitions and structural lemmas for Exists Extension Of Arc Vanishing Smooth Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionOfArcVanishingSmoothChartStatement.lean

import Mathlib
import Definitions.hex_fc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfArcVanishingSmoothChart
import Mathlib
import Definitions.hex_5b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter Topology NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.ShFam.BdArc (IsHolPts)


