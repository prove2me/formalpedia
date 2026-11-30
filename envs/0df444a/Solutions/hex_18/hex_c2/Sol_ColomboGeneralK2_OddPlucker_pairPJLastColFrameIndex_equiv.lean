-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.pairPJLastColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:59.665482+00:00
-- url     : https://prove2.me/submissions/7bdfbe28-5936-401f-bf21-8090e8b080a1

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_cb.hex_ff.Thm_ColomboGeneralK2_OddPlucker_pairRowFrameIndex_equiv
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairPJLastColFrameIndex p ((pairSumEquiv n).symm i) =
      Fin.succOrderEmb (n + 2) (qBigPJLast p hp0 i) := by
  let a := afterFirstPos p hp0
  have hpoint (u : Fin 2 ⊕ Fin n) : pairPJLastColFrameIndex p u =
      Fin.succOrderEmb (n + 2) (frontPerm a (pairRowFrameIndex n u)) := by
    rcases u with x | x
    · fin_cases x
      · change p = Fin.succ (frontPerm a 0)
        rw [frontPerm_zero]
        apply Fin.ext
        simp [a, afterFirstPos]
        omega
      · change Fin.last (n + 2) = Fin.succ (frontPerm a (Fin.last (n + 1)))
        rw [show Fin.last (n + 1) = (Fin.last n).succ by rfl, frontPerm_succ]
        rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · change (p : Nat) - 1 ≤ n
          omega
    · change commonColEmb p x = Fin.succ (frontPerm a ⟨(x : Nat) + 1, by omega⟩)
      let y : Fin (n + 1) := ⟨x, by omega⟩
      have hy : (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)) = y.succ := rfl
      rw [hy, frontPerm_succ]
      apply Fin.ext
      change ((p.succAbove ⟨(x : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat) =
        ((Fin.succ (a.succAbove y) : Fin (n + 3)) : Nat)
      by_cases h : y.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        have hfull : (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc < p := by
          change (x : Nat) + 1 < (p : Nat)
          change (x : Nat) < (p : Nat) - 1 at h
          omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hfull]
        rfl
      · have hle : a ≤ y.castSucc := le_of_not_gt h
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        have hfull : p ≤ (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc := by
          change (p : Nat) ≤ (x : Nat) + 1
          change (p : Nat) - 1 ≤ (x : Nat) at hle
          omega
        rw [Fin.succAbove_of_le_castSucc _ _ hfull]
        rfl
  rw [hpoint, pairRowFrameIndex_equiv]
  rfl
end ColomboGeneralK2.OddPlucker
