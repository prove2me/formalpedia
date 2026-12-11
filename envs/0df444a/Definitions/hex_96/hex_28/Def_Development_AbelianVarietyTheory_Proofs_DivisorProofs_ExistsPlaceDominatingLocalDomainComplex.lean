-- Prove2me | Definitions.hex_96.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceDominatingLocalDomainComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceDominatingLocalDomainComplex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T21:43:43.026071+00:00
-- url     : https://prove2.me/theorems/96285ed6-58ce-5d7b-8b9a-1257181cf37a
-- title:
--   Exists Place Dominating Local Domain Complex
-- statement:
--   Definitions and structural lemmas for Exists Place Dominating Local Domain Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceDominatingLocalDomainComplex.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_7a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplex
import Definitions.hex_e4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrimeStatement
import Definitions.hex_62.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalFiniteTypeSubringLeValuationSubringAStatement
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
namespace GlobalTheory.DvrDom
end GlobalTheory.DvrDom


