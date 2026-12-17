-- Prove2me | Definitions.hex_da.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:13.398793+00:00
-- url     : https://prove2.me/theorems/dabfd394-c818-5aba-b794-5453b50ee228
-- title:
--   Flag Pair Composition Exists Statement
-- statement:
--   Definitions and structural lemmas for Flag Pair Composition Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairCompositionExistsStatement.lean

import Mathlib
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExists
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains


