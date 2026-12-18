-- Prove2me | Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:35:03.452672+00:00
-- url     : https://prove2.me/theorems/f8b99ad0-291e-5324-ab32-851f840978ec
-- title:
--   Ck Presentation Invariant Statement
-- statement:
--   Definitions and structural lemmas for Ck Presentation Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkPresentationInvariantStatement.lean

import Mathlib
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariant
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


