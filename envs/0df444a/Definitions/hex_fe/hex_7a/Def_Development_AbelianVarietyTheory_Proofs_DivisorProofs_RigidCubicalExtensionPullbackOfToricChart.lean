-- Prove2me | Definitions.hex_fe.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidCubicalExtensionPullbackOfToricChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidCubicalExtensionPullbackOfToricChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:36:28.195873+00:00
-- url     : https://prove2.me/theorems/fe7a3b72-eb6a-5a21-baa4-87cf1763ce37
-- title:
--   Rigid Cubical Extension Pullback Of Toric Chart
-- statement:
--   Definitions and structural lemmas for Rigid Cubical Extension Pullback Of Toric Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidCubicalExtensionPullbackOfToricChart.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_53.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullCubicalOfGenericOfExt
import Definitions.hex_47.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsGenericRigidifiedGeneratorToricChartPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartCubExt
end GlobalTheory.ChartCubExt


