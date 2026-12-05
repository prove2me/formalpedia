-- Prove2me | solution 1 for GlobalTheory.T.formOrd_freeTopForm_eq_zero_of_isPrimeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:08.295407+00:00
-- url     : https://prove2.me/submissions/7c72559d-5053-4489-abf5-c9db08034589

import Mathlib
import Definitions.hex_16.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdFreeTopFormEqZeroOfIsPrimeOf
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_6a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdFreeTopFormEqZeroOfIsPrimeOfStatement
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_62.hex_10.Thm_GlobalTheory_formOrd_dForm_of_isPrimeOf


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L : Type} [Field L] (cL : ℂ →+* L) (Q : Subring L) (hQ : IsLocModel cL Q) (D : ℕ) (x : Fin D → Q),
  IsFreeGen Q (dForm (cL.codRestrict Q hQ.const_mem) x) →
  ∀ P : Place cL, P.IsPrimeOf Q → P.formOrd (dForm cL (fun i => (x i : L))) = 0 := by
  first | exact @GlobalTheory.formOrd_dForm_of_isPrimeOf | exact GlobalTheory.formOrd_dForm_of_isPrimeOf | (intros; apply GlobalTheory.formOrd_dForm_of_isPrimeOf <;> assumption)
end _root_.GlobalTheory.T
