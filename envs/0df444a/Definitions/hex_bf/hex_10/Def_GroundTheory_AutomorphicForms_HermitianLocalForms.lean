-- Prove2me | Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
-- name    : GroundTheory_AutomorphicForms_HermitianLocalForms
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:53:08.167155+00:00
-- url     : https://prove2.me/theorems/bf10e487-2701-5930-9147-f09fdc05c834
-- title:
--   Hermitian Local Forms
-- statement:
--   Definitions and structural lemmas for Hermitian Local Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open Module Matrix TensorProduct
section QuadConj
variable {F : Type*} [Field F] (a : F)
instance isQuadraticExtension_quadraticAlgebra :
    Algebra.IsQuadraticExtension F (QuadraticAlgebra F a 0) :=
  ⟨QuadraticAlgebra.finrank_eq_two a 0⟩
end QuadConj
section Coordinates
variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
end Coordinates
section BaseChange
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
  {d : K} (ψ : E ≃ₐ[K] QuadraticAlgebra K d 0) (R : Type*) [CommRing R] [Algebra K R]
def tensorQuadEquiv : R ⊗[K] E ≃ₐ[R] QuadraticAlgebra R (algebraMap K R d) 0 :=
  (Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans (quadTensorEquiv d R)
end BaseChange
section Congr
variable {A : Type*} [CommRing A] (s : A →+* A) {ι : Type*} [Fintype ι] [DecidableEq ι]
def IsCongr (H H' : Matrix ι ι A) : Prop :=
  ∃ P : Matrix ι ι A, IsUnit P.det ∧ (P.map s)ᵀ * H * P = H'
variable {s}
end Congr
section Bridge
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Bridge
section LocalQuad
variable {F : Type*} [Field F] (d : F) {ι : Type*} [Fintype ι] [DecidableEq ι]
end LocalQuad
end GroundTheory.Automorphic


