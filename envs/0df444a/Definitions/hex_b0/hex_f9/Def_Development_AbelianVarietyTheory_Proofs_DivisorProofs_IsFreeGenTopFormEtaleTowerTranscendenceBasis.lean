-- Prove2me | Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenTopFormEtaleTowerTranscendenceBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenTopFormEtaleTowerTranscendenceBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:29:03.833375+00:00
-- url     : https://prove2.me/theorems/b0f97402-0af9-585c-8e33-1eb91f435c3b
-- title:
--   Is Free Gen Top Form Etale Tower Transcendence Basis
-- statement:
--   Definitions and structural lemmas for Is Free Gen Top Form Etale Tower Transcendence Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFreeGenTopFormEtaleTowerTranscendenceBasis.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialIdealEqBotOfPderivStableNoConstantsStatement
import Definitions.hex_06.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicIndependentEtaleTowerCoordinatesStatement
import Definitions.hex_9f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOverMvPolynomialRangeEtaleTowerStatement
import Definitions.hex_61.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicMvPolynomialEvalAdjoinEtaleTowerCoordStatement
import Definitions.hex_af.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfSubringIsAlgebraicStatement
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


