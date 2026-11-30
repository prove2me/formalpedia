-- Prove2me | Definitions.hex_06.hex_2c.Def_DixJac_Defs
-- name    : DixJac_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:37.596805+00:00
-- url     : https://prove2.me/theorems/062c25c2-226d-5f7a-ad38-11b7c7d1d056
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean

module
public import Mathlib
set_option autoImplicit false
@[expose] public section
@[expose] public section
namespace WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
inductive Rel : FreeAlgebra R (σ ⊕ σ) → FreeAlgebra R (σ ⊕ σ) → Prop
  | inl_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inl j))
        (FreeAlgebra.ι R (Sum.inl j) * FreeAlgebra.ι R (Sum.inl i))
  | inr_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | inl_mul_inr_of_ne {i j : σ} (h : i ≠ j) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl i))
  | inl_mul_inr_self (i : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl i) + 1)
end WeylAlgebra
def WeylAlgebra (R : Type*) [CommRing R] (σ : Type*) : Type _ :=
  RingQuot (WeylAlgebra.Rel R σ)
namespace WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
instance : Ring (WeylAlgebra R σ) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ)))
instance : Algebra R (WeylAlgebra R σ) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R σ)))
instance : Inhabited (WeylAlgebra R σ) := ⟨0⟩
noncomputable def mkAlgHom : FreeAlgebra R (σ ⊕ σ) →ₐ[R] WeylAlgebra R σ :=
  RingQuot.mkAlgHom R (Rel R σ)
variable {σ}
noncomputable def of (v : σ ⊕ σ) : WeylAlgebra R σ :=
  mkAlgHom R σ (FreeAlgebra.ι R v)
end WeylAlgebra
namespace MvPolynomial
variable {k : Type*} [CommRing k]
variable {σ τ ι : Type*}
variable (k σ τ) in
/-- The type of regular functions from $k^σ$ to $k^τ$. -/
abbrev RegularFunction := τ → MvPolynomial σ k
namespace RegularFunction
noncomputable def Jacobian (F : RegularFunction k σ τ) :
    Matrix σ τ (MvPolynomial σ k) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (F j)
noncomputable def comp
    (F : RegularFunction k σ τ) (G : RegularFunction k τ ι) :
    RegularFunction k σ ι :=
  fun (i : ι) ↦ MvPolynomial.bind₁ F (G i)
variable (k σ) in
noncomputable def id : RegularFunction k σ σ := MvPolynomial.X
noncomputable def aeval {σ τ : Type*} {S₁ : Type*} [CommSemiring S₁] [Algebra k S₁]
    (F : RegularFunction k σ τ) : (σ → S₁) → τ → S₁ :=
  fun a t ↦ MvPolynomial.aeval a (F t)
end RegularFunction
end MvPolynomial
namespace JacobianConjecture
open MvPolynomial RegularFunction
def JacobianConjectureProp (k σ : Type*) [CommRing k] [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ (F : RegularFunction k σ σ), IsUnit F.Jacobian.det →
    ∃ (G : RegularFunction k σ σ), G.comp F = id k σ ∧
    F.comp G = id k σ
end JacobianConjecture
namespace Arxiv.«math.0608009»
open JacobianConjecture
variable {K : Type*} [Field K] [CharZero K]
variable (K) in
/-- The Dixmier Conjecture in dimension `n` ($DC_n$): every endomorphism of the `n`-th
Weyl algebra over `K` (a field of characteristic zero) is an automorphism. An algebra
endomorphism is an automorphism iff it is bijective. -/
def DixmierConjectureFor (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ
end Arxiv.«math.0608009»


