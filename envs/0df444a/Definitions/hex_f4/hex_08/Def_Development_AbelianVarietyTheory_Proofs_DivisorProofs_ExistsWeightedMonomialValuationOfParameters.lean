-- Prove2me | Definitions.hex_f4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialValuationOfParameters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialValuationOfParameters
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:52:34.616508+00:00
-- url     : https://prove2.me/theorems/f408a298-2e6c-5379-b97f-127da6d2ccfb
-- title:
--   Exists Weighted Monomial Valuation Of Parameters
-- statement:
--   Definitions and structural lemmas for Exists Weighted Monomial Valuation Of Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightedMonomialValuationOfParameters.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_0a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularIffIsQuasiRegularSeqOfIsLocalRing
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_2e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormUniformiserCons
import Definitions.hex_bc.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialPlaceStatement
import Definitions.hex_e0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueCoordinatesOfLocalModelBelowPlaceStatement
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
namespace GlobalTheory.MonoVal
def powCoeffMatrix {A : Type} [CommRing A] (n : ℕ) (t : A) (e : Fin n → ℕ) (w : Fin n → A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  fun i j => Fin.cases (if j = 0 then 1 else 0)
    (fun i' => Fin.cases (w i' * ((e i' : A) * t ^ (e i' - 1)))
      (fun j' => if j' = i' then t ^ e i' else 0) j) i
end GlobalTheory.MonoVal


