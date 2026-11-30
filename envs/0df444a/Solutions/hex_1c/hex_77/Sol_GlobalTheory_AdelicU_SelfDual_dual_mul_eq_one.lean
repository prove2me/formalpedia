-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.dual_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:13.671961+00:00
-- url     : https://prove2.me/submissions/ee74d035-b8cd-4159-9d1c-d60183bf78e3

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E}
  {Φ : Matrix (Fin k) (Fin n) E}
omit [NumberField F]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (hJ : J.det ≠ 0) (h1 : S * Φ = 1) :
    (J⁻¹ * (Φ.map (σ : E →+* E))ᵀ) * ((S.map (σ : E →+* E))ᵀ * J) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ J, ← Matrix.transpose_mul, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ (Ne.isUnit hJ)]
end GlobalTheory.AdelicU.SelfDual
