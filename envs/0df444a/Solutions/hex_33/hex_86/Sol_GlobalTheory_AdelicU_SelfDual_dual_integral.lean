-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.dual_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:05:44.662075+00:00
-- url     : https://prove2.me/submissions/3910f2c6-7433-4ebe-85c5-1fab76f1335a

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_f4.hex_3d.Thm_GlobalTheory_AdelicU_SelfDual_hform_col
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (hS : ∀ j, (fun i => S i j) ∈ L) (y : Fin n → E) (hy : y ∈ dualGlob σ J L) (j : Fin k) :
    (((S.map (σ : E →+* E))ᵀ * J) *ᵥ y) j ∈ (algebraMap (𝓞 E) E).range := by
  rw [← hform_col]
  exact hy _ (hS j)
end GlobalTheory.AdelicU.SelfDual
