-- Prove2me | Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:54:35.642202+00:00
-- url     : https://prove2.me/theorems/dfb2628a-6b52-46dc-b47c-a9be7bef1dd8
-- title:
--   Exists Coboundary Of Norm One In Subalgebra
-- statement:
--   Definitions and structural lemmas for Exists Coboundary Of Norm One In Subalgebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
theorem mapS_mul (s : F' ≃ₐ[F] F') {n : ℕ} (x y : Matrix (Fin n) (Fin n) F') :
    (x * y).map s = x.map s * y.map s :=
  Matrix.map_mul (f := (s : F' →+* F'))
theorem mapS_add (s : F' ≃ₐ[F] F') {n : ℕ} (x y : Matrix (Fin n) (Fin n) F') :
    (x + y).map s = x.map s + y.map s :=
  Matrix.map_add _ (map_add s) x y
theorem mapS_smul (s : F' ≃ₐ[F] F') {n : ℕ} (c : F') (x : Matrix (Fin n) (Fin n) F') :
    (c • x).map s = s c • x.map s := by
  ext i j; simp
def tw (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B) : Module.End F B where
  toFun v := ⟨(v : Matrix (Fin n) (Fin n) F').map s * ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F'),
    B.mul_mem (hB _ v.2) hδ⟩
  map_add' v w := by
    apply Subtype.ext
    simp [mapS_add, add_mul]
  map_smul' c v := by
    apply Subtype.ext
    have : ((c • v : B) : Matrix (Fin n) (Fin n) F') = algebraMap F F' c • (v : Matrix (Fin n) (Fin n) F') := by
      rw [algebraMap_smul]; rfl
    simp only [RingHom.id_apply]
    rw [this, mapS_smul, AlgEquiv.commutes, smul_mul_assoc, algebraMap_smul]
    rfl
def fix (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F')) :
    Subring (Matrix (Fin n) (Fin n) F') where
  carrier := {x | x ∈ B ∧ x.map s = x}
  mul_mem' ha hb := ⟨B.mul_mem ha.1 hb.1, by rw [mapS_mul, ha.2, hb.2]⟩
  one_mem' := ⟨B.one_mem, Matrix.map_one _ (map_zero s) (map_one s)⟩
  add_mem' ha hb := ⟨B.add_mem ha.1 hb.1, by rw [mapS_add, ha.2, hb.2]⟩
  zero_mem' := ⟨B.zero_mem, by ext; simp⟩
  neg_mem' {x} h := ⟨B.neg_mem h.1, by
    rw [show (-x).map s = -(x.map s) by ext; simp, h.2]⟩
def keyP (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F')) (δ : GL (Fin n) F') :
    Submodule (fix s B) (Matrix (Fin n) (Fin n) F') where
  carrier := {x | x ∈ B ∧ x.map s * ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') = x}
  zero_mem' := ⟨B.zero_mem, by ext; simp⟩
  add_mem' ha hb := ⟨B.add_mem ha.1 hb.1, by rw [mapS_add, add_mul, ha.2, hb.2]⟩
  smul_mem' r x hx := by
    refine ⟨?_, ?_⟩
    · rw [Subring.smul_def, smul_eq_mul]; exact B.mul_mem r.2.1 hx.1
    · rw [Subring.smul_def, smul_eq_mul, mapS_mul, r.2.2, mul_assoc, hx.2]
def sumMap (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (P : Submodule (fix s B) (Matrix (Fin n) (Fin n) F')) {ι : Type} [Fintype ι] (b : Module.Basis ι F F') :
    (ι → P) →ₗ[fix s B] Matrix (Fin n) (Fin n) F' where
  toFun v := ∑ i, b i • (v i : Matrix (Fin n) (Fin n) F')
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, Submodule.coe_smul, Subring.smul_def, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, Matrix.mul_smul]
end GlobalTheory.HilbertNinety


