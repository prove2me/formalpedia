-- Prove2me | Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T06:15:39.622496+00:00
-- url     : https://prove2.me/theorems/1b06eecc-caf8-541d-b667-a9a8253ff9db
-- title:
--   Unipotent Le Diagonal Stabiliser
-- statement:
--   Definitions and structural lemmas for Unipotent Le Diagonal Stabiliser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/UnipotentLeDiagonalStabiliser.lean

import Definitions.hex_ef.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_IsHaarMeasureDoubledGroup
import Definitions.hex_e3.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_PhiEqZeroIff
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Theorems.hex_71.hex_9f.Thm_GlobalTheory_EisBL_NilAlg_blk_form_iff
import Theorems.hex_9f.hex_be.Thm_GlobalTheory_EisBL_NilAlg_blk_mul
import Theorems.hex_a9.hex_31.Thm_GlobalTheory_EisBL_NilAlg_blk_zero
import Theorems.hex_93.hex_9f.Thm_GlobalTheory_EisBL_NilAlg_unip_iff_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.EisBL.NilAlg
namespace GlobalTheory.EisBL.DoubledUnipotentRadical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E] in
theorem matrixRep_mul {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n} (a b : G2 σ Y) : mat2 (a * b) = mat2 a * mat2 b := rfl
omit [NumberField E] in
theorem matrixRep_one {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n} : mat2 (1 : G2 σ Y) = 1 := rfl
omit [NumberField E] in
theorem matrix_inv_mul_doubled {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n} (a : G2 σ Y) : mat2 a⁻¹ * mat2 a = 1 :=
  Units.inv_mul a.1
omit [NumberField E] in
theorem diagCols_eq {n : ℕ} : diagCols (E := AE F E) (Fin n) =
    Matrix.fromRows (1 : Matrix (Fin n) (Fin n) (AE F E)) (1 : Matrix (Fin n) (Fin n) (AE F E)) := by
  unfold diagCols; rfl
omit [NumberField E] in
theorem unip_iff {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n} (g : G2 σ Y) :
    ((mat2 g - 1) * diagCols (E := AE F E) (Fin n) = 0 ∧
      Matrix.fromCols (1 : Matrix (Fin n) (Fin n) (AE F E)) (-1 : Matrix (Fin n) (Fin n) (AE F E)) * (mat2 g - 1) = 0) ↔
      ∃ X, mat2 g = blk X := by
  rw [diagCols_eq]; exact unip_iff_blk (mat2 g)
variable (σ) in

def nil2 {n : ℕ} (Y : Spc F E n) : Subgroup (G2 σ Y) where
  carrier := {g | (mat2 g - 1) * diagCols (Fin n) = 0 ∧
    Matrix.fromCols (1 : Matrix (Fin n) (Fin n) (AE F E)) (-1 : Matrix (Fin n) (Fin n) (AE F E)) * (mat2 g - 1) = 0}
  one_mem' := (unip_iff (1 : G2 σ Y)).2 ⟨0, by rw [matrixRep_one, blk_zero]⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨X, hX⟩ := (unip_iff a).1 ha
    obtain ⟨Z, hZ⟩ := (unip_iff b).1 hb
    exact (unip_iff (a * b)).2 ⟨X + Z, by rw [matrixRep_mul, hX, hZ, blk_mul]⟩
  inv_mem' := by
    intro a ha
    obtain ⟨X, hX⟩ := (unip_iff a).1 ha
    refine (unip_iff a⁻¹).2 ⟨-X, ?_⟩
    calc mat2 a⁻¹ = mat2 a⁻¹ * (blk X * blk (-X)) := by rw [blk_mul, add_neg_cancel, blk_zero, Matrix.mul_one]
      _ = (mat2 a⁻¹ * mat2 a) * blk (-X) := by rw [hX, Matrix.mul_assoc]
      _ = blk (-X) := by rw [matrix_inv_mul_doubled, Matrix.one_mul]
def eltA (σ : E →ₐ[F] E) {n : ℕ} (Y : Spc F E n) (Z : Matrix (Fin n) (Fin n) (AE F E))
    (hZ : phi (cA σ).toRingHom (incM F Y.J) Z = 0) : G2 σ Y :=
  ⟨⟨blk Z, blk (-Z), by rw [blk_mul, add_neg_cancel, blk_zero], by rw [blk_mul, neg_add_cancel, blk_zero]⟩,
    (blk_form_iff _ _ _).2 hZ⟩
end GlobalTheory.EisBL.DoubledUnipotentRadical


