-- Prove2me | Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:13:21.269154+00:00
-- url     : https://prove2.me/theorems/063bc678-54f8-510f-bd51-0e9fa499c9a8
-- title:
--   Flag Pair Composition Exists
-- statement:
--   Definitions and structural lemmas for Flag Pair Composition Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairCompositionExists.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_e7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackComposition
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
namespace GlobalTheory.Vert.Model.FlagPair
end GlobalTheory.Vert.Model.FlagPair


