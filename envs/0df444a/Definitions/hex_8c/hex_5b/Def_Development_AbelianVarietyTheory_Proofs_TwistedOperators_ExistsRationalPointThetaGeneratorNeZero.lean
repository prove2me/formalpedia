-- Prove2me | Definitions.hex_8c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:05.258478+00:00
-- url     : https://prove2.me/theorems/8c5b0b08-e962-5631-bc7e-f81fd644b30d
-- title:
--   Exists Rational Point Theta Generator Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Rational Point Theta Generator Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalPointThetaGeneratorNeZero.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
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
namespace GlobalTheory.ThetaNZ
end GlobalTheory.ThetaNZ


