-- Prove2me | Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:01.045487+00:00
-- url     : https://prove2.me/theorems/b02b1b7c-bff9-5631-b04c-b41e8de00364
-- title:
--   Second Integral Of Fubini
-- statement:
--   Definitions and structural lemmas for Second Integral Of Fubini, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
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
namespace GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B
def rowL (v : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi fun j => (v j • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).comp (LinearMap.proj j)
def matL (v : Fin 2 → ℂ) : M22 →ₗ[ℂ] M22 :=
  LinearMap.pi fun i => (rowL v).comp (LinearMap.proj i)
noncomputable def rM (m : Matrix (Fin 3) (Fin 3) ℂ) : M23 →ₗ[ℝ] M23 where
  toFun X := Matrix.of.symm (Matrix.of X * m)
  map_add' X Y := by
    show Matrix.of.symm ((Matrix.of X + Matrix.of Y) * m) =
      Matrix.of.symm (Matrix.of X * m) + Matrix.of.symm (Matrix.of Y * m)
    rw [Matrix.add_mul]
    rfl
  map_smul' c X := by
    show Matrix.of.symm ((c • Matrix.of X) * m) = c • Matrix.of.symm (Matrix.of X * m)
    rw [Matrix.smul_mul]
    rfl
noncomputable def tM (m : Matrix (Fin 3) (Fin 3) ℂ) : E5 →L[ℝ] E5 :=
  (LinearMap.toContinuousLinearMap (rM m)).prodMap (ContinuousLinearMap.id ℝ (Fin 2 → ℂ))
end GlobalTheory.CompanionTheory.SecToC


