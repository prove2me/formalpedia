-- Prove2me | Definitions.hex_6a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnOfFderivFamily
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnOfFderivFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:32:52.733134+00:00
-- url     : https://prove2.me/theorems/6af4f38b-10b9-5c49-98ab-b1a7a794ca9e
-- title:
--   Cont Diff On Of Fderiv Family
-- statement:
--   Definitions and structural lemmas for Cont Diff On Of Fderiv Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnOfFderivFamily.lean

import Mathlib
import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.jumpWindows
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.SmoothVectors
section Chart
variable {ι : Type} [Fintype ι] {a : ℕ}
def mulL : LieI ι a →ₗ[ℝ] LieI ι a →ₗ[ℝ] LieI ι a :=
  LinearMap.mk₂ ℝ (fun P Z => Matrix.of.symm (Matrix.of P * Matrix.of Z))
    (fun P P' Z => by
      change Matrix.of.symm ((Matrix.of P + Matrix.of P') * Matrix.of Z) = _
      rw [add_mul]; rfl)
    (fun c P Z => by
      change Matrix.of.symm ((c • Matrix.of P) * Matrix.of Z) = _
      rw [Matrix.smul_mul]; rfl)
    (fun P Z Z' => by
      change Matrix.of.symm (Matrix.of P * (Matrix.of Z + Matrix.of Z')) = _
      rw [mul_add]; rfl)
    (fun c P Z => by
      change Matrix.of.symm (Matrix.of P * (c • Matrix.of Z)) = _
      rw [Matrix.mul_smul]; rfl)
def mulC : LieI ι a →L[ℝ] LieI ι a →L[ℝ] LieI ι a :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (LieI ι a →ₗ[ℝ] LieI ι a) ≃ₗ[ℝ] (LieI ι a →L[ℝ] LieI ι a)).toLinearMap ∘ₗ mulL)
def invC (M : LieI ι a) : LieI ι a := Matrix.of.symm (Ring.inverse (Matrix.of M))
section Norm
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
def chart : LieI ι a ≃L[ℝ] Matrix (Fin a) (Fin a) (ι → ℂ) :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
end Norm
end Chart
section Orbit
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
end Orbit
end GlobalTheory.CompanionTheory.SmoothVectors
end


