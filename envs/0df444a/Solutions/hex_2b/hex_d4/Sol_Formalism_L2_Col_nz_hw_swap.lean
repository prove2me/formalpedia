-- Prove2me | solution 1 for Formalism.L2.Col.nz_hw_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:23.484638+00:00
-- url     : https://prove2.me/submissions/5339ca3c-86ca-42d6-83ce-c20b2e12b02f

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_d4.hex_8f.Thm_Formalism_L2_Col_nz_minor_swap_in
import Theorems.hex_81.hex_56.Thm_Formalism_L2_Col_nz_minor_swap_out
import Theorems.hex_83.hex_e2.Thm_Formalism_L2_Col_nz_tel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ν : Fin n → ℕ) (hν : Antitone ν) {a b : Fin n} (hab : a < b) (h : ν a = ν b) :
    rowAct K (n := n) (pM K (Equiv.swap a b))ᵀ (hw K le_rfl ν) = (-1) ^ ν b * hw K le_rfl ν := by
  unfold hw
  rw [map_prod]
  have h1 : ∀ i : Fin n, rowAct K (n := n) (pM K (Equiv.swap a b))ᵀ
      ((lpMinor K (i.val + 1) (by omega) (by omega)) ^ (ν i - nuNext ν i)) =
      (if b ≤ i then (-1 : MvPolynomial (Fin n × Fin n) K) ^ (ν i - nuNext ν i) else 1) *
        (lpMinor K (i.val + 1) (by omega) (by omega)) ^ (ν i - nuNext ν i) := by
    intro i
    rw [map_pow]
    by_cases hbi : b ≤ i
    · rw [if_pos hbi, nz_minor_swap_in K hab _ _ (by rw [Fin.le_def] at hbi; omega), neg_pow]
    · rw [if_neg hbi, one_mul]
      by_cases hai : i < a
      · rw [nz_minor_swap_out K hab _ _ (by rw [Fin.lt_def] at hai; omega)]
      · have hib : i.val + 1 < n := by
          rw [Fin.le_def] at hbi
          have := b.2
          omega
        have e1 : nuNext ν i = ν ⟨i.val + 1, hib⟩ := by
          unfold nuNext
          rw [dif_pos hib]
        have e2 : ν i ≤ ν a := hν (not_lt.mp hai)
        have e3 : ν b ≤ ν ⟨i.val + 1, hib⟩ := hν (by rw [Fin.le_def] at hbi ⊢; simp only; omega)
        have e4 : ν i - nuNext ν i = 0 := by rw [e1]; omega
        rw [e4, pow_zero, pow_zero]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum, nz_tel ν hν b]
end Formalism.L2.Col
