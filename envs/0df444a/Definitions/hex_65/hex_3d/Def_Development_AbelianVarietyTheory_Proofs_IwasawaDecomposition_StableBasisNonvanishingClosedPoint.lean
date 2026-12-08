-- Prove2me | Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:28:35.654737+00:00
-- url     : https://prove2.me/theorems/653d7e87-fdf1-51d3-bc45-294916b8c386
-- title:
--   Stable Basis Nonvanishing Closed Point
-- statement:
--   Definitions and structural lemmas for Stable Basis Nonvanishing Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StableBasisNonvanishingClosedPoint.lean

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.IntFam
end GlobalTheory.IntFam


