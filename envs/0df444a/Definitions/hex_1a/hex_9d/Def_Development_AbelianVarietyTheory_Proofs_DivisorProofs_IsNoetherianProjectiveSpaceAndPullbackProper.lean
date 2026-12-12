-- Prove2me | Definitions.hex_1a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProper
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProper
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:02.526886+00:00
-- url     : https://prove2.me/theorems/1a9d1f69-be36-5c71-86d5-c6ae6ce45c79
-- title:
--   Is Noetherian Projective Space And Pullback Proper
-- statement:
--   Definitions and structural lemmas for Is Noetherian Projective Space And Pullback Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNoetherianProjectiveSpaceAndPullbackProper.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


