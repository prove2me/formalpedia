-- Prove2me | solution 1 for ColomboGeneralK2.Odd.embeddingDispersion_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:54.525983+00:00
-- url     : https://prove2.me/submissions/a8b0b615-8e13-429a-befa-32775c90c332

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_9a.hex_8e.Thm_ColomboGeneralK2_Odd_orderEmb_start_add_le
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) :
    embeddingDispersion e =
      (e (Fin.last k) : Nat) - (e 0 : Nat) - k := by
  induction k with
  | zero => simp [embeddingDispersion]
  | succ k ih =>
      let e' : Fin (k + 1) ↪o Fin n :=
        (Fin.castLEOrderEmb (by omega : k + 1 ≤ k + 2)).comp e
      have ih' := ih e'
      have he'last : (e' (Fin.last k) : Nat) = (e ⟨k, by omega⟩ : Nat) := by
        rfl
      have he'zero : (e' 0 : Nat) = (e 0 : Nat) := by
        rfl
      rw [he'last, he'zero] at ih'
      rw [embeddingDispersion, Fin.sum_univ_castSucc]
      rw [show (∑ i : Fin k,
          ((e (Fin.succ i.castSucc) : Nat) -
            ((e (Fin.castSucc i.castSucc) : Nat) + 1))) =
          embeddingDispersion e' by rfl]
      rw [ih']
      have h01 : (e 0 : Nat) + k ≤ (e ⟨k, by omega⟩ : Nat) := by
        exact orderEmb_start_add_le e ⟨k, by omega⟩
      have h12 : (e ⟨k, by omega⟩ : Nat) + 1 ≤
          (e (Fin.last (k + 1)) : Nat) := by
        have hidx : (⟨k, by omega⟩ : Fin (k + 2)) < Fin.last (k + 1) := by
          change k < k + 1
          omega
        exact e.strictMono hidx
      change
        ((e ⟨k, by omega⟩ : Nat) - (e 0 : Nat) - k) +
          ((e (Fin.last (k + 1)) : Nat) - ((e ⟨k, by omega⟩ : Nat) + 1)) =
        (e (Fin.last (k + 1)) : Nat) - (e 0 : Nat) - (k + 1)
      omega
end ColomboGeneralK2.Odd
