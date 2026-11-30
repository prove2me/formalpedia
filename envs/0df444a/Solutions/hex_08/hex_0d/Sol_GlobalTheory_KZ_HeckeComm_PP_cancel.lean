-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.PP_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:37:55.966303+00:00
-- url     : https://prove2.me/submissions/07d2e092-007f-4418-858e-b99928139fdb

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_KZ_StabHecke_isCoprime_of_dvd_sub_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution {N l : ℕ} {y β : M₂} (h : PP N l (y * β)) (hβ : PP N l β) : PP N l y := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := hβ
  have e00 : (y * β) 0 0 = y 0 0 * β 0 0 + y 0 1 * β 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (y * β) 1 0 = y 1 0 * β 0 0 + y 1 1 * β 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e00] at a1 a4
  rw [e10] at a2 a3
  have cN : IsCoprime (β 0 0) (N : ℤ) := isCoprime_of_dvd_sub_one b1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : y 0 0 - 1 = (y 0 0 * β 0 0 + y 0 1 * β 1 0 - 1) - y 0 0 * (β 0 0 - 1) - y 0 1 * β 1 0 := by ring
    rw [e]; exact dvd_sub (dvd_sub a1 (dvd_mul_of_dvd_right b1 _)) (dvd_mul_of_dvd_right b2 _)
  · have : (N : ℤ) ∣ y 1 0 * β 0 0 := by
      have e : y 1 0 * β 0 0 = (y 1 0 * β 0 0 + y 1 1 * β 1 0) - y 1 1 * β 1 0 := by ring
      rw [e]; exact dvd_sub a2 (dvd_mul_of_dvd_right b2 _)
    exact cN.symm.dvd_of_dvd_mul_right this
  · have : (l : ℤ) ∣ y 1 0 * β 0 0 := by
      have e : y 1 0 * β 0 0 = (y 1 0 * β 0 0 + y 1 1 * β 1 0) - y 1 1 * β 1 0 := by ring
      rw [e]; exact dvd_sub a3 (dvd_mul_of_dvd_right b3 _)
    exact b4.symm.dvd_of_dvd_mul_right this
  · obtain ⟨t, ht⟩ := b3
    have : IsCoprime (y 0 0 * β 0 0) (l : ℤ) := by
      have e : y 0 0 * β 0 0 = (y 0 0 * β 0 0 + y 0 1 * β 1 0) + (l : ℤ) * (-(y 0 1 * t)) := by rw [ht]; ring
      rw [e]; exact a4.add_mul_left_left _
    exact this.of_mul_left_left
end GlobalTheory.KZ.HeckeComm
