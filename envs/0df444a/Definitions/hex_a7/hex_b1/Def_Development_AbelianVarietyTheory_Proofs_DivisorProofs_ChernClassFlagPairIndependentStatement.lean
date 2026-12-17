-- Prove2me | Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:05.843969+00:00
-- url     : https://prove2.me/theorems/a7b1751c-a6af-5e17-8efb-fabb2f4a0dc0
-- title:
--   Chern Class Flag Pair Independent Statement
-- statement:
--   Definitions and structural lemmas for Chern Class Flag Pair Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFlagPairIndependentStatement.lean

import Mathlib
import Definitions.hex_f9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairIndependent
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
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


