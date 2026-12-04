-- Prove2me | Definitions.hex_f9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:28.697397+00:00
-- url     : https://prove2.me/theorems/f9c43a7a-bd78-5b11-8bfa-9ff578a433aa
-- title:
--   Normalized Mul Pullback Commutes Base Change
-- statement:
--   Definitions and structural lemmas for Normalized Mul Pullback Commutes Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalizedMulPullbackCommutesBaseChange.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeExBC
end GlobalTheory.HeckeExBC


