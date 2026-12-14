-- Prove2me | Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:04:49.773581+00:00
-- url     : https://prove2.me/theorems/c1892327-835d-5537-9847-d0f5391ae5ec
-- title:
--   Pullback Theta Family Galois Twist Fixes Integral Famil Statement
-- statement:
--   Definitions and structural lemmas for Pullback Theta Family Galois Twist Fixes Integral Famil Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement.lean

import Mathlib
import Definitions.hex_1e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamil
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


