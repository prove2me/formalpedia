-- Prove2me | Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:38:01.115549+00:00
-- url     : https://prove2.me/theorems/66f9e6e6-fbcb-50b9-a486-c6bc9e10d65e
-- title:
--   Presentation Flag Filtration Exists Statement
-- statement:
--   Definitions and structural lemmas for Presentation Flag Filtration Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationFlagFiltrationExistsStatement.lean

import Mathlib
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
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


