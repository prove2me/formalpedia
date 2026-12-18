-- Prove2me | Definitions.hex_d8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:46.44331+00:00
-- url     : https://prove2.me/theorems/d803ead6-f422-5a6f-b102-1d8170825189
-- title:
--   Normal Common Refinement Models
-- statement:
--   Definitions and structural lemmas for Normal Common Refinement Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalCommonRefinementModels.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZeroStatement
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelProductClosedImmersionStatement
import Definitions.hex_33.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProductStatement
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
namespace GlobalTheory.DomThird
end GlobalTheory.DomThird


