-- Prove2me | Definitions.hex_31.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegreeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:05:54.301871+00:00
-- url     : https://prove2.me/theorems/315fe51c-850b-55dd-a740-306e2dc13a26
-- title:
--   Chern Class Pullback Fibre Degree Statement
-- statement:
--   Definitions and structural lemmas for Chern Class Pullback Fibre Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassPullbackFibreDegreeStatement.lean

import Mathlib
import Definitions.hex_6d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegree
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


