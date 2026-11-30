-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:40.906606+00:00
-- url     : https://prove2.me/submissions/9358b400-db79-4127-b73b-359e40b4be92

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution {g : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (Fin g → ℂ))
    (he : ∀ z w : Fin g → ℂ, (z ⬝ᵥ star w).re = ∑ a, e.repr z a * e.repr w a)
    (Hm : Matrix (Fin g) (Fin g) ℂ) (v : ι → Fin g → ℂ) :
    (Matrix.of fun i j => (v i ⬝ᵥ Hm.mulVec (star (v j))).im).det =
      (e.det v) ^ 2 * Complex.normSq Hm.det := by
  let S : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := (-Complex.I) • Matrix.toLin' Hm.transpose
  let SR : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) := S.restrictScalars ℝ
  let M := LinearMap.toMatrix e e SR
  let P := e.toMatrix v
  have hS : ∀ z w : Fin g → ℂ, (z ⬝ᵥ Hm.mulVec (star w)).im = (S z ⬝ᵥ star w).re := by
    intro z w
    have h1 : z ⬝ᵥ Hm.mulVec (star w) = Hm.transpose.mulVec z ⬝ᵥ star w := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have h2 : S z = (-Complex.I) • Hm.transpose.mulVec z := by
      simp [S]
    rw [h1, h2, smul_dotProduct]
    simp [Complex.mul_re]
  have hM : ∀ z a, e.repr (SR z) a = ∑ c, M a c * e.repr z c := by
    intro z a
    have := LinearMap.toMatrix_mulVec_repr e e SR z
    rw [← this]
    rfl
  have hG : (Matrix.of fun i j => (v i ⬝ᵥ Hm.mulVec (star (v j))).im) =
      P.transpose * M.transpose * P := by
    ext i j
    simp only [Matrix.of_apply, hS, Matrix.mul_apply, Matrix.transpose_apply]
    rw [he]
    have : ∀ a, e.repr (S (v i)) a = ∑ c, M a c * e.repr (v i) c := fun a => hM (v i) a
    simp only [this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [P, Module.Basis.toMatrix_apply]
    ring
  have hdetM : M.det = Complex.normSq Hm.det := by
    have h1 : M.det = LinearMap.det SR := LinearMap.det_toMatrix e SR
    have h2 : LinearMap.det SR = Complex.normSq (LinearMap.det S) := by
      rw [show LinearMap.det SR = Algebra.norm ℝ (LinearMap.det S) from
        LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    rw [h1, h2]
    simp only [S, LinearMap.det_smul, LinearMap.det_toLin', Matrix.det_transpose, map_mul, map_pow]
    simp
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hdetM,
    Module.Basis.det_apply]
  ring
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
