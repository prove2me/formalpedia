-- Prove2me | Definitions.hex_82.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:45:31.019677+00:00
-- url     : https://prove2.me/theorems/824cdf2c-6f88-5683-b3f2-849be87a5f70
-- title:
--   Dvr Place Ord Eq Along Etale Tower
-- statement:
--   Definitions and structural lemmas for Dvr Place Ord Eq Along Etale Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceOrdEqAlongEtaleTower.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapMaximalIdealEqOfFormallyUnramifiedStatement
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.UnramOrd
variable {k K : Type} [Field k] [Field K] {c : k →+* K}
def incl (E : Place c) {T : Subring K} (h : E.Contains T) : T →+* E.ring :=
  T.subtype.codRestrict E.ring fun x => h x x.2
end GlobalTheory.FieldPair.UnramOrd
namespace GlobalTheory.FieldPair.UnramOrd
variable {k K : Type} [Field k] [Field K] {c : k →+* K}
end GlobalTheory.FieldPair.UnramOrd
namespace GlobalTheory.FieldPair.UnramOrd
end GlobalTheory.FieldPair.UnramOrd


