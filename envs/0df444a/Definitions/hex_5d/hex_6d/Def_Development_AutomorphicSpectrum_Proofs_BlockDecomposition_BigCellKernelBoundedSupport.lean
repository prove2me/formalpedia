-- Prove2me | Definitions.hex_5d.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:01.125102+00:00
-- url     : https://prove2.me/theorems/5d6d98c1-3b0e-5212-bcbe-405d51800e58
-- title:
--   Big Cell Kernel Bounded Support
-- statement:
--   Definitions and structural lemmas for Big Cell Kernel Bounded Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BigCellKernelBoundedSupport.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GroundTheory.Heights₂.Theta
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.BigCell.PhdSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def flat (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) : (Fin 2 × Fin 2 → F) → ℂ :=
  fun X => Φ (Matrix.of fun i j => X (i, j))
def ent4 (r v : Fin 2 → F) : Fin 2 × Fin 2 → F :=
  fun ij => (![r, v] : Fin 2 → Fin 2 → F) ij.1 ij.2
def entHomeo : (Fin 2 × Fin 2 → F) ≃ₜ Matrix (Fin 2) (Fin 2) F where
  toFun X := Matrix.of fun i j => X (i, j)
  invFun A := fun ij => A ij.1 ij.2
  left_inv X := rfl
  right_inv A := rfl
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    exact continuous_apply (i, j)
  continuous_invFun := by
    refine continuous_pi fun ij => ?_
    exact (continuous_apply ij.2).comp (continuous_apply ij.1)
variable [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.BigCell.PhdSupp
namespace GlobalTheory.CompanionTheory.BigCell
end GlobalTheory.CompanionTheory.BigCell


