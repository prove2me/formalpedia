-- Prove2me | Definitions.hex_fc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfArcVanishingSmoothChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfArcVanishingSmoothChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:47:36.921581+00:00
-- url     : https://prove2.me/theorems/fcccb713-b703-5eea-938e-ed369ec3302c
-- title:
--   Exists Extension Of Arc Vanishing Smooth Chart
-- statement:
--   Definitions and structural lemmas for Exists Extension Of Arc Vanishing Smooth Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionOfArcVanishingSmoothChart.lean

import Mathlib
import Definitions.hex_5b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroZero
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimit
import Definitions.hex_48.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRadicalOfHolomorphicRatioTendsto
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
open GlobalTheory.ShFam.BdArc GlobalTheory.TangentOrigin
noncomputable section
namespace GlobalTheory.CompHS
end GlobalTheory.CompHS


