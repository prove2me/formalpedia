-- Prove2me | Definitions.hex_55.hex_29.Def_DixJac_Basic
-- name    : DixJac_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:47:28.360132+00:00
-- url     : https://prove2.me/theorems/5529de63-bd6d-54c5-ba32-411fa2359968
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Theorems.hex_b5.hex_f5.Thm_WeylAlgebra_of_inl_mul_comm
public import Theorems.hex_83.hex_29.Thm_WeylAlgebra_of_inr_mul_comm

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial
section aevalComm
variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]
open scoped IsMulCommutative in
/-- Evaluation of polynomials at a pairwise commuting family `f` in a possibly noncommutative
`R`-algebra, through the commutative subalgebra that `f` generates. -/
noncomputable def aevalComm (f : σ → A) (h : ∀ i j, Commute (f i) (f j)) :
    MvPolynomial σ R →ₐ[R] A :=
  haveI := Algebra.isMulCommutative_adjoin R (s := Set.range f)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  letI : CommRing (Algebra.adjoin R (Set.range f)) := inferInstance
  (Algebra.adjoin R (Set.range f)).val.comp
    (aeval (S₁ := Algebra.adjoin R (Set.range f)) fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))
@[simp]
theorem aevalComm_X (i : σ) : aevalComm (R := R) f h (X i) = f i := by
  simp [aevalComm]
end aevalComm
namespace WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
noncomputable abbrev x (i : σ) : WeylAlgebra R σ := of R (Sum.inl i)
noncomputable abbrev y (i : σ) : WeylAlgebra R σ := of R (Sum.inr i)
theorem x_commute (i j : σ) : Commute (x R i) (x R j) := of_inl_mul_comm R i j
theorem y_commute (i j : σ) : Commute (y R i) (y R j) := of_inr_mul_comm R i j
variable {R}
variable (R σ)
noncomputable def ι : MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  aevalComm (x R) (x_commute R)
noncomputable def η : MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  aevalComm (y R) (y_commute R)
variable {R σ}
@[simp] theorem ι_X (i : σ) : ι R σ (X i) = x R i := aevalComm_X _ _ i
@[simp] theorem η_X (i : σ) : η R σ (X i) = y R i := aevalComm_X _ _ i
variable (R σ)
noncomputable def repGen : σ ⊕ σ → Module.End R (MvPolynomial σ R)
  | Sum.inl i => LinearMap.mulLeft R (X i)
  | Sum.inr i => -(pderiv i).toLinearMap
theorem pderiv_pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hp, Pi.single_apply]
    split_ifs <;> simp [add_comm, add_left_comm]
noncomputable def rep : WeylAlgebra R σ →ₐ[R] Module.End R (MvPolynomial σ R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (repGen R σ), by
    classical
    rintro _ _ ⟨⟩
    · refine LinearMap.ext fun p => ?_
      simp only [map_mul, FreeAlgebra.lift_ι_apply, repGen, Module.End.mul_apply,
        LinearMap.mulLeft_apply]
      ring
    · refine LinearMap.ext fun p => ?_
      simp [repGen, pderiv_pderiv_comm]
    · rename_i i j hij
      refine LinearMap.ext fun p => ?_
      simp [repGen, Derivation.leibniz, pderiv_X, Ne.symm hij]
    · rename_i i
      refine LinearMap.ext fun p => ?_
      simp [repGen, Derivation.leibniz, pderiv_X]⟩
variable {R σ}
end WeylAlgebra


