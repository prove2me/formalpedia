-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegDual.det_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:48:13.254004+00:00
-- url     : https://prove2.me/submissions/eb892989-e71b-4664-b030-b4829db86d68

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Theorems.hex_0c.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegDual_dual_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegDual
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K)
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegDual
theorem _root_.solution (B : V →ₗ[K] V' →ₗ[K] K) {n : ℕ}
    (b₀ b : Basis (Fin n) K V) (b₀' b' : Basis (Fin n) K V')
    (h₀ : ∀ y q, b₀'.repr y q = B (b₀ q) y) (hb : ∀ y q, b'.repr y q = B (b q) y) :
    b₀'.det b' = (b₀.det b)⁻¹ := by
  have h1 : b₀'.toMatrix b' = (b.toMatrix b₀).transpose := by
    ext p q
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, h₀,
      dual_symm B b b' hb, LinearMap.flip_apply]
  have h2 : (b.toMatrix b₀).det * (b₀.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  rw [Basis.det_apply, Basis.det_apply, h1, Matrix.det_transpose]
  exact eq_inv_of_mul_eq_one_left h2
end GlobalTheory.CompanionTheory.Ar.Crv.DegDual
