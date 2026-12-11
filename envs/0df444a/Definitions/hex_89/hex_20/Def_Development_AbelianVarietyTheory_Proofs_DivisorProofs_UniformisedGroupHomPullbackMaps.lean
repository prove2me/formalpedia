-- Prove2me | Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomPullbackMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomPullbackMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:27:31.766732+00:00
-- url     : https://prove2.me/theorems/89209d77-e577-56e4-a80e-569bfc4fa429
-- title:
--   Uniformised Group Hom Pullback Maps
-- statement:
--   Definitions and structural lemmas for Uniformised Group Hom Pullback Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupHomPullbackMaps.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.Mum.Two.PullLin
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
end GlobalTheory.Mum.Two.PullLin


