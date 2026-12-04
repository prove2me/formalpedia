-- Prove2me | Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:54:04.327429+00:00
-- url     : https://prove2.me/theorems/bffa324d-7f51-5a31-911b-0fa0b179bf57
-- title:
--   Exists Rational Point Theta Generator Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Rational Point Theta Generator Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalPointThetaGeneratorNeZeroStatement.lean

import Mathlib
import Definitions.hex_8c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZero
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory


