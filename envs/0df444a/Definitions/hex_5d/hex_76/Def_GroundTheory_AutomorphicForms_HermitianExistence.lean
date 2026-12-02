-- Prove2me | Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
-- name    : GroundTheory_AutomorphicForms_HermitianExistence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T15:21:43.013359+00:00
-- url     : https://prove2.me/theorems/5d7633ea-74aa-523c-9311-9d1f89247b86
-- title:
--   Hermitian Existence
-- statement:
--   Definitions and structural lemmas for Hermitian Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistence.lean

import Mathlib
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain NumberField.InfinitePlace.Completion
section Conj
variable {R A B : Type*} [Field R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra.IsQuadraticExtension R A] [Algebra.IsQuadraticExtension R B]
end Conj
section BaseChange
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable (R : Type*) [Field R] [Algebra K R]
instance isQuadraticExtension_tensor : Algebra.IsQuadraticExtension R (R ⊗[K] E) where
  finrank_eq_two' := by
    rw [Module.finrank_baseChange, Algebra.IsQuadraticExtension.finrank_eq_two]
variable {R}
end BaseChange
section GramRing
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {W : Type*} [AddCommGroup W] [Module A W] {ι : Type*} [Fintype ι] [DecidableEq ι]
end GramRing
section Local
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable (R : Type*) [Field R] [Algebra K R]
variable {V W : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module (R ⊗[K] E) W]
def HermitianForm.IsometricLocal (h : HermitianForm K E V) (hR : HermitianForm R (R ⊗[K] E) W) :
    Prop :=
  ∃ (m : ℕ) (b : Basis (Fin m) E V) (c : Basis (Fin m) (R ⊗[K] E) W),
    IsCongr (conjHom R (R ⊗[K] E))
      ((gram h.toSesq b).map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E))
      (gram hR.toSesq c)
variable {R}
end Local
section Coordinates
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {d : K} (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0)
variable (R : Type*) [Field R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R}
end Coordinates
section Real
variable {K E : Type*} [Field K] [NumberField K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {d : K} (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0)
variable {w : InfinitePlace K} (hw : w.IsReal)
end Real
section WeakApproximation
variable {K : Type*} [Field K] [NumberField K]
end WeakApproximation
section Main
variable {K E : Type*} [Field K] [NumberField K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
end Main
end GroundTheory.Automorphic


