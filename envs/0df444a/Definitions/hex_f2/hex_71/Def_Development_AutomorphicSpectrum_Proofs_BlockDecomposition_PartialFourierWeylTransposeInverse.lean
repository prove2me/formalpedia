-- Prove2me | Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:23.149296+00:00
-- url     : https://prove2.me/theorems/f27115e8-eeda-5065-bcdf-eade54f8f92d
-- title:
--   Partial Fourier Weyl Transpose Inverse
-- statement:
--   Definitions and structural lemmas for Partial Fourier Weyl Transpose Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def kr (a b : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
  Matrix.kroneckerMap (· * ·) a bᵀ
noncomputable def gI (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (Y : Matrix (Fin 2) (Fin 2) F)
    (y : Fin 2 → F) (N : Fin 2 × Fin 2 → F) : ℂ :=
  Φ (cat3 (toM N) y) * (ψ (∑ i, ∑ j, N (i, j) * Y i j) : ℂ)
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac


