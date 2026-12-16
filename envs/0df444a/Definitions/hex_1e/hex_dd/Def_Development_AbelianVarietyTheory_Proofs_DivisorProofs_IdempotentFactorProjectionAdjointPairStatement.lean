-- Prove2me | Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:11.587061+00:00
-- url     : https://prove2.me/theorems/1edddfc5-3909-5371-af74-f2f312007dd1
-- title:
--   Idempotent Factor Projection Adjoint Pair Statement
-- statement:
--   Definitions and structural lemmas for Idempotent Factor Projection Adjoint Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentFactorProjectionAdjointPairStatement.lean

import Mathlib
import Definitions.hex_57.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorProjectionAdjointPair
import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam


