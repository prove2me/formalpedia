-- Prove2me | Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAevalDvrPlaceRingUniformiserResidueLifts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAevalDvrPlaceRingUniformiserResidueLifts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:57:10.356045+00:00
-- url     : https://prove2.me/theorems/1deb5341-8c86-52be-86b0-76d7dd5d2000
-- title:
--   Flat Aeval Dvr Place Ring Uniformiser Residue Lifts
-- statement:
--   Definitions and structural lemmas for Flat Aeval Dvr Place Ring Uniformiser Residue Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAevalDvrPlaceRingUniformiserResidueLifts.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_a9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoePolyMapX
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GraphLocal.FlatPlace
open MvPolynomial
instance isPrime_span_X_zero (m : ℕ) :
    (Ideal.span {(X 0 : MvPolynomial (Fin (m + 1)) ℂ)}).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero 0)).2 X_prime
end GlobalTheory.GraphLocal.FlatPlace
namespace GlobalTheory.GraphLocal.FlatPlace
open MvPolynomial
variable {K κ : Type} [Field K] [Field κ] [Algebra ℂ K] [Algebra ℂ κ]
end GlobalTheory.GraphLocal.FlatPlace


