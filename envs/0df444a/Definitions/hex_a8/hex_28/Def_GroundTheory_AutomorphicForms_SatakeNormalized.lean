-- Prove2me | Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
-- name    : GroundTheory_AutomorphicForms_SatakeNormalized
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:23:56.649737+00:00
-- url     : https://prove2.me/theorems/a82852ae-88fb-5852-8140-c3a61ac40ae2
-- title:
--   Satake Normalized
-- statement:
--   Definitions and structural lemmas for Satake Normalized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_96.hex_59.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_mem_borel
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_d9.hex_74.Thm_GroundTheory_Automorphic_Measures_modularCharacter_borel
import Theorems.hex_07.hex_f1.Thm_GroundTheory_Automorphic_Measures_modulus_units
import Theorems.hex_b0.hex_07.Thm_GroundTheory_Automorphic_Spherical_qF_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer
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
namespace GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
namespace Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
theorem prod_zpow_eq_zpow_sum {G₀ : Type*} [CommGroupWithZero G₀] {a : G₀} (ha : a ≠ 0)
    {ι : Type*} (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]
variable (F) in

theorem modulus_uniformizer :
    Measures.modulus (GLnLocal.uniformizer F : F) = ((qF F : ℝ≥0))⁻¹ := by
  borelize F
  have h := Measures.modulus_units (uniformizerUnit F)
  rw [coe_uniformizerUnit] at h
  rw [h, GroundTheory.LocalField.distribHaarChar_eq_modulus, coe_uniformizerUnit,
    GroundTheory.LocalField.modulus_of_ne_zero,
    GroundTheory.LocalField.ord_uniformizer (irreducible_uniformizer F)]
  · simp [qF, GroundTheory.LocalField.residueCard]
  · exact (uniformizerUnit F).ne_zero
def rhoPair (l : Fin n → ℤ) : ℤ := ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * l i
variable (F n) in

def torusBorel (l : Fin n → ℤ) : blockUpper F n (id : Fin n → Fin n) :=
  ⟨torusPow F n l, torusPow_mem_borel F n l⟩
variable (F) in

def halfModulus (l : Fin n → ℤ) : ℂ :=
  sqrtModular F n id (torusBorel F n l)
theorem halfModulus_add (l l' : Fin n → ℤ) :
    halfModulus F (l + l') = halfModulus F l * halfModulus F l' := by
  rw [halfModulus, halfModulus, halfModulus, ← map_mul]
  congr 1
  exact Subtype.ext (torusPow_add l l')
theorem halfModulus_zero : halfModulus F (0 : Fin n → ℤ) = 1 := by
  rw [halfModulus, ← map_one (sqrtModular F n id)]
  congr 1
  exact Subtype.ext torusPow_zero
variable (F) in

def sqrtQ : ℂ := ((NNReal.sqrt (qF F : ℝ≥0) : ℝ) : ℂ)
theorem qF_nnreal_ne_zero : ((qF F : ℝ≥0)) ≠ 0 := by
  exact_mod_cast (qF_pos (F := F)).ne'
theorem sqrtQ_ne_zero : sqrtQ F ≠ 0 := by
  rw [sqrtQ, Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Ne, NNReal.sqrt_eq_zero]
  exact qF_nnreal_ne_zero
theorem modularCharacter_torusBorel (l : Fin n → ℤ) :
    Measure.modularCharacter (torusBorel F n l) = ((qF F : ℝ≥0)) ^ (-rhoPair l) := by
  rw [Measures.modularCharacter_borel]
  have hd : ∀ i, (((torusBorel F n l : blockUpper F n (id : Fin n → Fin n)) : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i i = (GLnLocal.uniformizer F : F) ^ l i := fun i => by
    simp [torusBorel, coe_torusPow]
  simp only [hd, map_zpow₀, modulus_uniformizer]
  rw [rhoPair, ← Finset.sum_neg_distrib, ← prod_zpow_eq_zpow_sum qF_nnreal_ne_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [inv_zpow', ← zpow_mul]
  congr 1
  ring
theorem halfModulus_eq (l : Fin n → ℤ) : halfModulus F l = sqrtQ F ^ (-rhoPair l) := by
  have h1 : NNReal.sqrt (Measure.modularCharacter (torusBorel F n l)) =
      NNReal.sqrt (qF F : ℝ≥0) ^ (-rhoPair l) := by
    rw [modularCharacter_torusBorel, NNReal.sqrt_eq_iff_eq_sq, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, NNReal.sq_sqrt]
  change ((NNReal.sqrt (Measure.modularCharacter (torusBorel F n l)) : ℝ) : ℂ) = _
  rw [h1, NNReal.coe_zpow, Complex.ofReal_zpow]
  rfl
theorem halfModulus_ne_zero (l : Fin n → ℤ) : halfModulus F l ≠ 0 := by
  rw [halfModulus_eq]
  exact zpow_ne_zero _ sqrtQ_ne_zero
variable (F n) in

def halfPoint : Fin n → ℂˣ :=
  fun i => Units.mk0 (halfModulus F (Pi.single i 1)) (halfModulus_ne_zero _)
variable (F n) in

def normHom : Multiplicative (Fin n → ℤ) →* LaurentRing n where
  toFun l := single (Multiplicative.toAdd l) (halfModulus F (Multiplicative.toAdd l))
  map_one' := by
    rw [toAdd_one, halfModulus_zero]
    rfl
  map_mul' a b := by
    rw [toAdd_mul, halfModulus_add, single_mul_single]
variable (F n) in

def normalize : LaurentRing n →ₐ[ℂ] LaurentRing n :=
  AddMonoidAlgebra.lift ℂ (LaurentRing n) (Fin n → ℤ) (normHom F n)
variable (F n) in

def torusLevi (l : Fin n → ℤ) : levi F n (id : Fin n → Fin n) :=
  ⟨torusPow F n l, mem_levi.2 fun i j hij => by
    rw [coe_torusPow, Matrix.diagonal_apply_ne _ (by simpa using hij)]⟩
variable (F) in

def paramChar (z : Fin n → ℂˣ) : levi F n (id : Fin n → Fin n) →* ℂ :=
  unramifiedChar (z * halfPoint F n)
theorem isUnramified_paramChar (z : Fin n → ℂˣ) : IsUnramified (paramChar F z) :=
  isUnramified_unramifiedChar _
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
variable (μ) in

def satakeTransform : SphericalHecke μ (F := F) (n := n) →ₐ[ℂ] LaurentRing n :=
  (normalize F n).comp (satakeHom μ)
end Spherical
end GroundTheory.Automorphic


