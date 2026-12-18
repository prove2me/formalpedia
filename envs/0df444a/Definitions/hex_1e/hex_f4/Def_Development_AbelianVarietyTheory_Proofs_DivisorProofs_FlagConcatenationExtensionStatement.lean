-- Prove2me | Definitions.hex_1e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagConcatenationExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagConcatenationExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:36:10.103292+00:00
-- url     : https://prove2.me/theorems/1ef4068e-2ff1-5bf9-affa-3aa82fd8b729
-- title:
--   Flag Concatenation Extension Statement
-- statement:
--   Definitions and structural lemmas for Flag Concatenation Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagConcatenationExtensionStatement.lean

import Mathlib
import Definitions.hex_b8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagConcatenationExtension
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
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


