-- Prove2me | Definitions.hex_9a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordAdjointPrimitiveOfTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordAdjointPrimitiveOfTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:27.392242+00:00
-- url     : https://prove2.me/theorems/9a356053-34c9-589b-a67e-46741aa02099
-- title:
--   Line Bundle Iso Mumford Adjoint Primitive Of Twist Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Mumford Adjoint Primitive Of Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoMumfordAdjointPrimitiveOfTwistStatement.lean

import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordAdjointPrimitiveOfTwist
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


