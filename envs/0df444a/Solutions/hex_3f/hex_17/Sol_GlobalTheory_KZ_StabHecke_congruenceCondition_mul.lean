-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.congruenceCondition_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:14:03.283335+00:00
-- url     : https://prove2.me/submissions/0b3f72c2-336d-4259-8dd9-8e1da64d40a7

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution {N l : ℕ} {m m' : Matrix (Fin 2) (Fin 2) ℤ} (h : PP N l m) (h' : PP N l m') : PP N l (m * m') := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have e00 : (m * m') 0 0 = m 0 0 * m' 0 0 + m 0 1 * m' 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (m * m') 1 0 = m 1 0 * m' 0 0 + m 1 1 * m' 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e00]
    have e : m 0 0 * m' 0 0 + m 0 1 * m' 1 0 - 1 = (m 0 0 - 1) * m' 0 0 + (m' 0 0 - 1) + m 0 1 * m' 1 0 := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left a1 _) b1) (dvd_mul_of_dvd_right b2 _)
  · rw [e10]; exact dvd_add (dvd_mul_of_dvd_left a2 _) (dvd_mul_of_dvd_right b2 _)
  · rw [e10]; exact dvd_add (dvd_mul_of_dvd_left a3 _) (dvd_mul_of_dvd_right b3 _)
  · rw [e00]
    obtain ⟨t, ht⟩ := b3
    rw [ht, show m 0 1 * ((l : ℤ) * t) = (l : ℤ) * (m 0 1 * t) by ring]
    exact (a4.mul_left b4).add_mul_left_left _
end GlobalTheory.KZ.StabHecke
