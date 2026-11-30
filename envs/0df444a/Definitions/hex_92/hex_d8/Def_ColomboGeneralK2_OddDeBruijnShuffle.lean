-- Prove2me | Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
-- name    : ColomboGeneralK2_OddDeBruijnShuffle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:24:12.212596+00:00
-- url     : https://prove2.me/theorems/92d8dd25-2da2-4e2a-8852-1e61261ff7a8
-- title:
--   Odd De Bruijn Shuffle
-- statement:
--   Definitions and structural lemmas for Odd De Bruijn Shuffle, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


set_option autoImplicit true
namespace ColomboGeneralK2
open scoped BigOperators
noncomputable section
def groupedPairColumnEquiv (m : Nat) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  Odd.groupedColumnEquiv m
@[simp]
theorem groupedPairColumnEquiv_left_val (m : Nat) (q : Fin m) :
    ((groupedPairColumnEquiv m (Sum.inl q) : Fin (2 * m)) : Nat) = q := by
  simp [groupedPairColumnEquiv, Odd.groupedColumnEquiv]
@[simp]
theorem groupedPairColumnEquiv_right_val (m : Nat) (q : Fin m) :
    ((groupedPairColumnEquiv m (Sum.inr q) : Fin (2 * m)) : Nat) = q + m := by
  simp [groupedPairColumnEquiv, Odd.groupedColumnEquiv]
def sumSideEquiv (m : Nat) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun
    | Sum.inl q => (q, 0)
    | Sum.inr q => (q, 1)
  invFun qside := if qside.2 = 0 then Sum.inl qside.1 else Sum.inr qside.1
  left_inv x := by rcases x with q | q <;> simp
  right_inv qside := by
    rcases qside with ⟨q, side⟩
    fin_cases side <;> simp
def perfectShufflePerm (m : Nat) : Equiv.Perm (Fin (2 * m)) :=
  ((groupedPairColumnEquiv m).symm.trans (sumSideEquiv m)).trans
    (pairColumnEquiv m)
def groupedSelectedPairMatrix {R I : Type*} {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun row col ↦
    match (groupedPairColumnEquiv m).symm col with
    | Sum.inl q => Z (pairs.get q) row 0
    | Sum.inr q => Z (pairs.get q) row 1
end
end ColomboGeneralK2


