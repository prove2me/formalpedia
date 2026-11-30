-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.mem_Gam_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:24:28.354189+00:00
-- url     : https://prove2.me/submissions/1611b263-3bb5-4381-a4c4-f9df4063d5aa

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_7e.hex_a0.Thm_GlobalTheory_KZ_StabHecke_zmod_eq_one_iff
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
theorem _root_.solution (N l : ℕ) (g : SL(2, ℤ)) (α m : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * α = m) (hα1 : (N : ℤ) ∣ α 1 0) (hα2 : (l : ℤ) ∣ α 1 0)
    (hα3 : IsCoprime (α 0 0) N) (hα4 : IsCoprime (α 0 0) l) (hm1 : (N : ℤ) ∣ m 0 0 - α 0 0)
    (hm2 : (N : ℤ) ∣ m 1 0) (hm3 : (l : ℤ) ∣ m 1 0) : g ∈ Gam N l := by
  have e00 : m 0 0 = g 0 0 * α 0 0 + g 0 1 * α 1 0 := by
    rw [← h]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : m 1 0 = g 1 0 * α 0 0 + g 1 1 * α 1 0 := by
    rw [← h]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rw [Matrix.det_fin_two] at this; exact this
  have h1 : (N : ℤ) ∣ g 0 0 - 1 := by
    have : (N : ℤ) ∣ (g 0 0 - 1) * α 0 0 := by
      have e : (g 0 0 - 1) * α 0 0 = (m 0 0 - α 0 0) - g 0 1 * α 1 0 := by rw [e00]; ring
      rw [e]; exact dvd_sub hm1 (dvd_mul_of_dvd_right hα1 _)
    exact hα3.symm.dvd_of_dvd_mul_right this
  have h2 : (N : ℤ) ∣ g 1 0 := by
    have : (N : ℤ) ∣ g 1 0 * α 0 0 := by
      have e : g 1 0 * α 0 0 = m 1 0 - g 1 1 * α 1 0 := by rw [e10]; ring
      rw [e]; exact dvd_sub hm2 (dvd_mul_of_dvd_right hα1 _)
    exact hα3.symm.dvd_of_dvd_mul_right this
  have h3 : (l : ℤ) ∣ g 1 0 := by
    have : (l : ℤ) ∣ g 1 0 * α 0 0 := by
      have e : g 1 0 * α 0 0 = m 1 0 - g 1 1 * α 1 0 := by rw [e10]; ring
      rw [e]; exact dvd_sub hm3 (dvd_mul_of_dvd_right hα2 _)
    exact hα4.symm.dvd_of_dvd_mul_right this
  have h4 : (N : ℤ) ∣ g 1 1 - 1 := by
    have e : g 1 1 - 1 = -(g 0 0 - 1) * g 1 1 + g 0 1 * g 1 0 := by linear_combination hdet
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr h1) _) (dvd_mul_of_dvd_right h2 _)
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    refine ⟨(zmod_eq_one_iff N _).mpr h1, (zmod_eq_one_iff N _).mpr h4, ?_⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
  · rw [CongruenceSubgroup.Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h3
end GlobalTheory.KZ.StabHecke
