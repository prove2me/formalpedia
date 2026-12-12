-- Prove2me | Definitions.hex_eb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:16:16.848381+00:00
-- url     : https://prove2.me/theorems/eb1fab1e-1c05-59cc-b2cf-0ec30a73e0c1
-- title:
--   Is Symmetric Frame Pullback Mumford Frame Galois Twist Statement
-- statement:
--   Definitions and structural lemmas for Is Symmetric Frame Pullback Mumford Frame Galois Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement.lean

import Mathlib
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwist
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


