-- Prove2me | Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:14.356668+00:00
-- url     : https://prove2.me/theorems/5ad8b0b2-f30b-53f6-bef6-b9a7d3089725
-- title:
--   Local Functional Section Translation
-- statement:
--   Definitions and structural lemmas for Local Functional Section Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionTranslation.lean

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
noncomputable def rightMulHomeo (h : GL (Fin 3) F) :
    Matrix (Fin 2) (Fin 3) F ≃ₜ Matrix (Fin 2) (Fin 3) F where
  toFun X := X * (h : Matrix (Fin 3) (Fin 3) F)
  invFun X := X * ((h⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
  left_inv X := by
    show X * (h : Matrix (Fin 3) (Fin 3) F) * ((h⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = X
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  right_inv X := by
    show X * ((h⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * (h : Matrix (Fin 3) (Fin 3) F) = X
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  continuous_toFun := Continuous.matrix_mul continuous_id continuous_const
  continuous_invFun := Continuous.matrix_mul continuous_id continuous_const
end GlobalTheory.CompanionTheory.LFTrans


