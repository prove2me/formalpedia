-- Prove2me | Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValues
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValues
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:29:07.772829+00:00
-- url     : https://prove2.me/theorems/6232c3c0-3c82-5f66-8f84-bf6ab0c3bbdf
-- title:
--   Pulled Back Local Function Eq Mul Of Values
-- statement:
--   Definitions and structural lemmas for Pulled Back Local Function Eq Mul Of Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PulledBackLocalFunctionEqMulOfValues.lean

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
namespace GlobalTheory.HeckeEx
end GlobalTheory.HeckeEx


