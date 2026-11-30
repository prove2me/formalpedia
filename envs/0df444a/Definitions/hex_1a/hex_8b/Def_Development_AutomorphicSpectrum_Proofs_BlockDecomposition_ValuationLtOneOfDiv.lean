-- Prove2me | Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:51.836162+00:00
-- url     : https://prove2.me/theorems/1a8b68b1-8545-56f5-a78f-cdb5d93883ee
-- title:
--   Valuation Lt One Of Div
-- statement:
--   Definitions and structural lemmas for Valuation Lt One Of Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def rowM {k : ℕ} (η : Fin (k + 1) → F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.of fun i j => if i = Fin.last k then η j else 0
theorem rowM_mul {k : ℕ} (η : Fin (k + 1) → F) :
    rowM η * rowM η = η (Fin.last k) • rowM η := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i = Fin.last k
  · simp [rowM, hi]
  · simp [rowM, hi]
def hGL {k : ℕ} (η : Fin (k + 1) → F) (hu : 1 - η (Fin.last k) ≠ 0) : GL (Fin (k + 1)) F where
  val := 1 - rowM η
  inv := 1 + (1 - η (Fin.last k))⁻¹ • rowM η
  val_inv := by
    rw [sub_mul, one_mul, mul_add, mul_one, mul_smul_comm, rowM_mul, smul_smul]
    have : (1 - η (Fin.last k))⁻¹ * η (Fin.last k) = (1 - η (Fin.last k))⁻¹ - 1 := by
      field_simp
      ring
    rw [this, sub_smul, one_smul]
    abel
  inv_val := by
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, rowM_mul, smul_smul]
    have : (1 - η (Fin.last k))⁻¹ * η (Fin.last k) = (1 - η (Fin.last k))⁻¹ - 1 := by
      field_simp
      ring
    rw [this, sub_smul, one_smul]
    abel
def g0 (m c : ℕ) : GL (Fin m) F where
  val := ((uniformizer F : F) ^ (c + 1))⁻¹ • 1
  inv := ((uniformizer F : F) ^ (c + 1)) • 1
  val_inv := by
    have : (uniformizer F : F) ^ (c + 1) ≠ 0 := pow_ne_zero _ (uniformizer_ne_zero F)
    rw [smul_mul_smul_comm, inv_mul_cancel₀ this, one_mul, one_smul]
  inv_val := by
    have : (uniformizer F : F) ^ (c + 1) ≠ 0 := pow_ne_zero _ (uniformizer_ne_zero F)
    rw [smul_mul_smul_comm, mul_inv_cancel₀ this, one_mul, one_smul]
section Integrals
variable [MeasurableSpace F] [BorelSpace F]
end Integrals
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
end


