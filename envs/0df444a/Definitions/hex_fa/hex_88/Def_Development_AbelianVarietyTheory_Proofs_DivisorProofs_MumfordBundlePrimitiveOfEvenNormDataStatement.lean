-- Prove2me | Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormDataStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:12:19.640828+00:00
-- url     : https://prove2.me/theorems/fa8815ce-998b-5e0a-af22-71126ab69a3f
-- title:
--   Mumford Bundle Primitive Of Even Norm Data Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Primitive Of Even Norm Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePrimitiveOfEvenNormDataStatement.lean

import Mathlib
import Definitions.hex_49.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormData
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two


