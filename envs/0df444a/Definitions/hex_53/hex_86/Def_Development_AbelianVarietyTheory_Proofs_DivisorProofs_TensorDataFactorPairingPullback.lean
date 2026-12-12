-- Prove2me | Definitions.hex_53.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:01.629432+00:00
-- url     : https://prove2.me/theorems/5386f587-cf9f-5068-87bb-30a516a1a176
-- title:
--   Tensor Data Factor Pairing Pullback
-- statement:
--   Definitions and structural lemmas for Tensor Data Factor Pairing Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataFactorPairingPullback.lean

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_59.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamPtsPull
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLambdaGeneratorZpowWithPeriodsStatement
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoGluedFromLinCombPullbackStatement
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiextensionGeneratorBezoutCombinationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.TensPair
end GlobalTheory.TensPair


