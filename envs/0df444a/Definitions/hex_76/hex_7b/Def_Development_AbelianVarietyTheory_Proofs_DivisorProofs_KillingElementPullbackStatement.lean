-- Prove2me | Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KillingElementPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KillingElementPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:28.386413+00:00
-- url     : https://prove2.me/theorems/767baf07-17a8-51df-8483-721a2389fe22
-- title:
--   Killing Element Pullback Statement
-- statement:
--   Definitions and structural lemmas for Killing Element Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KillingElementPullbackStatement.lean

import Mathlib
import Definitions.hex_5a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KillingElementPullback
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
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


