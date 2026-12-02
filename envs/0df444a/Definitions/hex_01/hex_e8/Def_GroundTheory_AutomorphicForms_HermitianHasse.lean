-- Prove2me | Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
-- name    : GroundTheory_AutomorphicForms_HermitianHasse
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T13:03:46.956133+00:00
-- url     : https://prove2.me/theorems/01e8a5ae-de00-5566-8438-279cefa38445
-- title:
--   Hermitian Hasse
-- statement:
--   Definitions and structural lemmas for Hermitian Hasse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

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
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
section Diagonalize
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
  [Algebra.IsSeparable F A]
end Diagonalize
section LocCongr
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def LocCongr (K : Type*) [Field K] [Algebra K E] [Algebra.IsQuadraticExtension K E] (R : Type*)
    [CommRing R] [Algebra K R] (H H' : Matrix ι ι E) : Prop :=
  IsCongr (conjBase K E R) (H.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E))
    (H'.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E))
variable {R : Type*} [CommRing R] [Algebra K R]
omit [Algebra.IsQuadraticExtension K E] in

theorem IsCongr.submatrix {B : Type*} [CommRing B] {s : B →+* B} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (e : κ ≃ ι) {H H' : Matrix ι ι B} (h : IsCongr s H H') :
    IsCongr s (H.submatrix e e) (H'.submatrix e e) := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨P.submatrix e e, by rwa [det_submatrix_equiv_self], ?_⟩
  rw [← submatrix_map, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
variable {V V' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
variable (R) in

def HermitianForm.IsometricAt (h : HermitianForm K E V) (h' : HermitianForm K E V') : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) E V) (b' : Basis (Fin n) E V'),
    LocCongr K R (gram h'.toSesq b') (gram h.toSesq b)
end LocCongr
section Coordinates
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : K} {ψ : E ≃ₐ[K] QuadraticAlgebra K d 0} (hψ : ∀ x, ψ (conj K E x) = star (ψ x))
include hψ
abbrev diagE (E : Type*) [Field E] [Algebra K E] (a : ι → K) : Matrix ι ι E :=
  diagonal fun i => algebraMap K E (a i)
end Coordinates
section Main
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {V V' : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V']
  [Module E V'] [FiniteDimensional E V']
variable [NumberField K]
end Main
section Disc
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {d : K} {ψ : E ≃ₐ[K] QuadraticAlgebra K d 0}
variable [NumberField K]
variable {V V' : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V']
  [Module E V'] [FiniteDimensional E V']
end Disc
end GroundTheory.Automorphic


