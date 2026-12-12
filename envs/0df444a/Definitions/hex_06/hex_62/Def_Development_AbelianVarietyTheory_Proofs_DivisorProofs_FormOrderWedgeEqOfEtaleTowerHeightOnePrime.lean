-- Prove2me | Definitions.hex_06.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrderWedgeEqOfEtaleTowerHeightOnePrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrderWedgeEqOfEtaleTowerHeightOnePrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:55:19.633853+00:00
-- url     : https://prove2.me/theorems/06625573-4556-521c-b837-e46479f888c6
-- title:
--   Form Order Wedge Eq Of Etale Tower Height One Prime
-- statement:
--   Definitions and structural lemmas for Form Order Wedge Eq Of Etale Tower Height One Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormOrderWedgeEqOfEtaleTowerHeightOnePrime.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtalePolynomialPlaceToPlaceStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenWedgeFormOfFormallyEtaleMvPolynomialStatement
import Definitions.hex_ff.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerWedgeFormMapEqSmulOfBasisStatement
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
namespace GlobalTheory.FieldPair
end GlobalTheory.FieldPair


