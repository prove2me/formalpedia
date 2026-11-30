-- Prove2me | solution 1 for GlobalTheory.T.isNormalScheme_pullback_spMap_of_isNormalScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T18:23:20.251804+00:00
-- url     : https://prove2.me/submissions/325a555e-2b94-4516-b9ac-ecd5f3bc1046

import Mathlib
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNormalSchemePullbackSpMapOfAlgebra
import Mathlib
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_00.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNormalSchemePullbackSpMapOfAlgebraStatement
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_isNormalScheme_pullback_spMap_of_algebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (F K A : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [CommRing A] [Algebra F A], (∀ (P : Ideal A) [P.IsPrime], IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) → ∀ (Q : Ideal (TensorProduct F A K)) [Q.IsPrime], IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) → ∀ (F K : Type) [Field F] [CharZero F] [Field K] (c : F →+* K) (Y : Scheme.{0}) (g : Y ⟶ Sp F), GlobalTheory.IsNormalScheme Y → GlobalTheory.IsNormalScheme (pullback g (spMap c)) := by
  first | exact @GlobalTheory.isNormalScheme_pullback_spMap_of_algebra | exact GlobalTheory.isNormalScheme_pullback_spMap_of_algebra | (intros; apply GlobalTheory.isNormalScheme_pullback_spMap_of_algebra <;> assumption)
end _root_.GlobalTheory.T
