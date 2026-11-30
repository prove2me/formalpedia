-- Prove2me | Definitions.hex_39.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationTensorLiftsIffProjections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationTensorLiftsIffProjections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:03.271261+00:00
-- url     : https://prove2.me/theorems/3933ace1-ef07-5b71-999c-f56a818603ab
-- title:
--   Hodge Filtration Tensor Lifts Iff Projections
-- statement:
--   Definitions and structural lemmas for Hodge Filtration Tensor Lifts Iff Projections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationTensorLiftsIffProjections.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SqLift.ProdFil
variable {R : Type} [CommRing R] {I : Ideal R}
end GlobalTheory.SqLift.ProdFil


