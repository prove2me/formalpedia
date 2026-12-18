-- Prove2me | Definitions.hex_ef.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairsConnectedNormalModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairsConnectedNormalModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:36:14.208171+00:00
-- url     : https://prove2.me/theorems/efc07781-c69e-52c7-ba55-12763ff3722c
-- title:
--   Flag Pairs Connected Normal Model
-- statement:
--   Definitions and structural lemmas for Flag Pairs Connected Normal Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairsConnectedNormalModel.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_e1.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormalStatement
import Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootFlagPullbackStatement
import Definitions.hex_3d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullDivisorClassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
namespace GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.FlagPairChain


