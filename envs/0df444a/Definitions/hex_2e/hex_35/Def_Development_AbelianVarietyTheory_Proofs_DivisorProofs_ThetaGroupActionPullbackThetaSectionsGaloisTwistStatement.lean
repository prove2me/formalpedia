-- Prove2me | Definitions.hex_2e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionPullbackThetaSectionsGaloisTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionPullbackThetaSectionsGaloisTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:41.499315+00:00
-- url     : https://prove2.me/theorems/2e3518a1-4d96-5cec-a58b-cd83d5123487
-- title:
--   Theta Group Action Pullback Theta Sections Galois Twist Statement
-- statement:
--   Definitions and structural lemmas for Theta Group Action Pullback Theta Sections Galois Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGroupActionPullbackThetaSectionsGaloisTwistStatement.lean

import Mathlib
import Definitions.hex_8e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionPullbackThetaSectionsGaloisTwist
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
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
open GlobalTheory.Mum GlobalTheory.Mum.Conj


