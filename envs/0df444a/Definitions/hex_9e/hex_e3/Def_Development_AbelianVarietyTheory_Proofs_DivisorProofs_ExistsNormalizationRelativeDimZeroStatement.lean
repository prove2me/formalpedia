-- Prove2me | Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:41:51.688965+00:00
-- url     : https://prove2.me/theorems/9ee3c5f3-6fb6-54f0-8335-3994b5c85623
-- title:
--   Exists Normalization Relative Dim Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Normalization Relative Dim Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalizationRelativeDimZeroStatement.lean

import Mathlib
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZero
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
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


