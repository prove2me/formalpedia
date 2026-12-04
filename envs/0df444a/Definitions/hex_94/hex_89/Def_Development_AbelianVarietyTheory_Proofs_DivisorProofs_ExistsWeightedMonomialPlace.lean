-- Prove2me | Definitions.hex_94.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:44:46.505266+00:00
-- url     : https://prove2.me/theorems/9489e511-8715-5caa-8ecc-16e4aa629f1d
-- title:
--   Exists Weighted Monomial Place
-- statement:
--   Definitions and structural lemmas for Exists Weighted Monomial Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightedMonomialPlace.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSpanOfWeightedHomogeneousRelationQuasiReStatement
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedHomogenisationStatement
import Definitions.hex_8f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrLocPrincipalPrimeStatement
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
namespace GlobalTheory
open MvPolynomial
end GlobalTheory


