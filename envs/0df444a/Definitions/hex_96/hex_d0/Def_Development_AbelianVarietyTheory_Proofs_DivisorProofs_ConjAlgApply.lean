-- Prove2me | Definitions.hex_96.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAlgApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAlgApply
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:31:06.11155+00:00
-- url     : https://prove2.me/theorems/96d0560f-ab75-4b37-ab6c-92a992f39280
-- title:
--   Conj Alg Apply
-- statement:
--   Definitions and structural lemmas for Conj Alg Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjAlgApply.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ConjugateAlgebraLemmas
open Matrix
def conjAlg {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) K where
  toFun M := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * (g : Matrix (Fin n) (Fin n) K)
  map_one' := by simp
  map_mul' M N := by
    have h : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (M * N) * (g : Matrix (Fin n) (Fin n) K)
        = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * ((g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) * N * (g : Matrix (Fin n) (Fin n) K) := by rw [h, Matrix.mul_one, Matrix.mul_assoc ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) M N]
      _ = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * (g : Matrix (Fin n) (Fin n) K) * (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * N * (g : Matrix (Fin n) (Fin n) K)) := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have h : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]
end GlobalTheory.ConjugateAlgebraLemmas


