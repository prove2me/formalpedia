-- Prove2me | Definitions.hex_fb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyCompletelyReducible
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyCompletelyReducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:21.777014+00:00
-- url     : https://prove2.me/theorems/fbd0a346-4e9a-502c-ba4f-ad6c4964cfa3
-- title:
--   Left Translate Matrix Poly Completely Reducible
-- statement:
--   Definitions and structural lemmas for Left Translate Matrix Poly Completely Reducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/LeftTranslateMatrixPolyCompletelyReducible.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleToMatrixIffIsSemisimpleRepresStatement
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationOfISupRangeEquivariantStatement
import Definitions.hex_d1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGroupHomRangeEqOfAutStableStatement
import Definitions.hex_ad.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebraStatement
import Definitions.hex_65.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleKroneckerPowerTransposeStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyTensorFormPropertiesStatement
import Theorems.hex_9b.hex_48.Thm_GlobalTheory_T_matrixKroneckerPower_tensorAction_algebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin
theorem ltr_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] (g h : Matrix ι ι ℂ) (f : MvPolynomial (ι × ι) ℂ) :
    ltr (g * h) f = ltr h (ltr g f) := by
  have : ltr (g * h) = (ltr h).comp (ltr g) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [ltr, MvPolynomial.aeval_X, AlgHom.comp_apply, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this]; rfl
theorem ltr_one_left {ι : Type} [Fintype ι] [DecidableEq ι] (f : MvPolynomial (ι × ι) ℂ) :
    ltr (1 : Matrix ι ι ℂ) f = f := by
  have : ltr (1 : Matrix ι ι ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [ltr, MvPolynomial.aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · simp
  rw [this]; rfl
noncomputable def ltrRep {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] (ρ : G →* Matrix ι ι ℂ) :
    Representation ℂ G (MvPolynomial (ι × ι) ℂ) where
  toFun g := (ltr (ρ g⁻¹)).toLinearMap
  map_one' := by
    refine LinearMap.ext fun f => ?_
    simp [ltr_one_left]
  map_mul' g h := by
    refine LinearMap.ext fun f => ?_
    simp [ltr_mul_left]
noncomputable def dualPowRep {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] (ρ : G →* Matrix ι ι ℂ) (n : ℕ) :
    Representation ℂ G ((Fin n → ι) → ℂ) where
  toFun g := Matrix.toLin' (tpow n (ρ g⁻¹))ᵀ
  map_one' := by
    rw [inv_one, map_one, ((GlobalTheory.T.matrixKroneckerPower_tensorAction_algebra ι ℂ).1 n).1, transpose_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by
    rw [_root_.mul_inv_rev, map_mul, ((GlobalTheory.T.matrixKroneckerPower_tensorAction_algebra ι ℂ).1 n).2.1, transpose_mul, Matrix.toLin'_mul]; rfl
end GlobalTheory.ClassFin


