-- Prove2me | Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:13.844091+00:00
-- url     : https://prove2.me/theorems/713595f0-5261-5eb3-9928-99e3ab48aea5
-- title:
--   Exists Right Translate
-- statement:
--   Definitions and structural lemmas for Exists Right Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRightTranslate.lean

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
namespace GlobalTheory.CompanionTheory.SchwartzTranslateC
noncomputable def rightMulLin (h : GL (Fin 3) ℂ) : Ad3.K.LC.M23 ≃ₗ[ℝ] Ad3.K.LC.M23 where
  toFun X := Matrix.of.symm (Matrix.of X * (h : Matrix (Fin 3) (Fin 3) ℂ))
  invFun X := Matrix.of.symm (Matrix.of X * ((h⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ))
  map_add' X Y := by
    exact Matrix.add_mul (Matrix.of X) (Matrix.of Y) (h : Matrix (Fin 3) (Fin 3) ℂ)
  map_smul' c X := by
    exact Matrix.smul_mul c (Matrix.of X) (h : Matrix (Fin 3) (Fin 3) ℂ)
  left_inv X := by
    change Matrix.of.symm (Matrix.of (Matrix.of.symm (Matrix.of X * (h : Matrix (Fin 3) (Fin 3) ℂ))) *
      ((h⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)) = X
    rw [Equiv.apply_symm_apply, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one, Equiv.symm_apply_apply]
  right_inv X := by
    change Matrix.of.symm (Matrix.of (Matrix.of.symm (Matrix.of X *
      ((h⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ))) * (h : Matrix (Fin 3) (Fin 3) ℂ)) = X
    rw [Equiv.apply_symm_apply, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mul_one, Equiv.symm_apply_apply]
noncomputable def rightMulProd (h : GL (Fin 3) ℂ) :
    (Ad3.K.LC.M23 × (Fin 2 → ℂ)) ≃L[ℝ] (Ad3.K.LC.M23 × (Fin 2 → ℂ)) :=
  ((rightMulLin h).prodCongr (LinearEquiv.refl ℝ (Fin 2 → ℂ))).toContinuousLinearEquiv
end GlobalTheory.CompanionTheory.SchwartzTranslateC


