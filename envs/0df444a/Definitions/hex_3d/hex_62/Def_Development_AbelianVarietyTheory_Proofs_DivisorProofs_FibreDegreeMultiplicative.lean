-- Prove2me | Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:19:11.637282+00:00
-- url     : https://prove2.me/theorems/3d6206e5-9011-5b8e-a053-4c4ab11b0b89
-- title:
--   Fibre Degree Multiplicative
-- statement:
--   Definitions and structural lemmas for Fibre Degree Multiplicative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreDegreeMultiplicative.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.Vert.Model.Hom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.Vert.Model.Hom


