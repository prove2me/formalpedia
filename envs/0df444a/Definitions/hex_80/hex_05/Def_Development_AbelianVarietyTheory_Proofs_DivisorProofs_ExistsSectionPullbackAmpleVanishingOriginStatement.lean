-- Prove2me | Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackAmpleVanishingOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackAmpleVanishingOriginStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:45.687485+00:00
-- url     : https://prove2.me/theorems/80057b65-58e4-5f08-abae-c409247ea096
-- title:
--   Exists Section Pullback Ample Vanishing Origin Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Pullback Ample Vanishing Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPullbackAmpleVanishingOriginStatement.lean

import Mathlib
import Definitions.hex_e7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackAmpleVanishingOrigin
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


