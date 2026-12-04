-- Prove2me | solution 1 for GlobalTheory.T.residuePlace_eval_ne_zero_inv_mem_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:56:42.288798+00:00
-- url     : https://prove2.me/submissions/54dfb2c5-5494-4f39-b618-cfb8e82380a8

import Mathlib
import Definitions.hex_fc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePlaceEvalNeZeroInvMemOfIsUnit
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePlaceEvalNeZeroInvMemOfIsUnitStatement
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_ba.hex_11.Thm_P2M_GlobalTheory_FieldPair_eval__residue_ne_zero_and_inv_mem_of_isUnit_0588f088f330
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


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
theorem _root_.solution : ∀ {L K : Type} [Field L] [Field K] (cL : ℂ →+* L) (cK : ℂ →+* K) (Q : Subring L) (hQ : IsLocModel cL Q)
  (S : Place cL) (ψ : S.ring →+* K) (F : Place cK), S.Contains Q → (∀ a, ψ (S.const a) = cK a) →
  (∀ a : K, a ∈ F.ring ↔ ∃ q : S.ring, (q : L) ∈ Q ∧ ψ q = a) →
  ∀ (m : ℕ) (z : Fin m → Q) (zs : Fin m → S.ring), (∀ i, (zs i : L) = z i) →
  (∀ P : MvPolynomial (Fin m) ℂ, P ≠ 0 → IsUnit (MvPolynomial.eval₂ (cL.codRestrict Q hQ.const_mem) z P)) →
  ∀ P : MvPolynomial (Fin m) ℂ, P ≠ 0 → MvPolynomial.eval₂ cK (fun i => ψ (zs i)) P ≠ 0 ∧
    (MvPolynomial.eval₂ cK (fun i => ψ (zs i)) P)⁻¹ ∈ F.ring := by
  first | exact @GlobalTheory.FieldPair.eval₂_residue_ne_zero_and_inv_mem_of_isUnit | exact GlobalTheory.FieldPair.eval₂_residue_ne_zero_and_inv_mem_of_isUnit | (intros; apply GlobalTheory.FieldPair.eval₂_residue_ne_zero_and_inv_mem_of_isUnit <;> assumption)
end _root_.GlobalTheory.T
