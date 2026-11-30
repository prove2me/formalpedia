-- Prove2me | Definitions.hex_e9.hex_86.Def_DixJac_Construction
-- name    : DixJac_Construction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:06:11.454475+00:00
-- url     : https://prove2.me/theorems/e9867eca-628c-54b5-a14c-643c90a45c2c
-- title:
--   Construction
-- statement:
--   Definitions and structural lemmas for Construction, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Construction.lean

module
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_af.hex_25.Thm_P2M_WeylAlgebra___commute_17828e83c9ac
public import Theorems.hex_55.hex_3e.Thm_P2M_WeylAlgebra_y_mul___c332f79c13c0
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply


set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial
namespace WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
theorem derivation_eq_sum (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (f : MvPolynomial σ R) : D f = ∑ m, D (X m) * pderiv m f := by
  classical
  have hsum : ∀ (s : Finset σ) (c : σ → MvPolynomial σ R) (g : MvPolynomial σ R),
      (∑ m ∈ s, c m • pderiv m) g = ∑ m ∈ s, c m * pderiv m g := by
    intro s c g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      simp [ih]
  have : D = ∑ m, D (X m) • pderiv m := by
    apply MvPolynomial.derivation_ext
    intro n
    rw [hsum]
    simp [pderiv_X, Pi.single_apply]
  conv_lhs => rw [this]
  rw [hsum]
noncomputable def vf (A : Matrix σ σ (MvPolynomial σ R)) (i : σ) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ j, A i j • pderiv j
theorem vf_apply (A : Matrix σ σ (MvPolynomial σ R)) (i : σ) (f : MvPolynomial σ R) :
    vf A i f = ∑ j, A i j * pderiv j f := by
  rw [vf]
  have hsum : ∀ (s : Finset σ),
      (∑ j ∈ s, A i j • pderiv j) f = ∑ j ∈ s, A i j * pderiv j f := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      simp [ih]
  exact hsum Finset.univ
theorem vf_X (A : Matrix σ σ (MvPolynomial σ R)) (i m : σ) : vf A i (X m) = A i m := by
  classical
  simp [vf_apply, pderiv_X, Pi.single_apply]
variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)
theorem vf_F {A : Matrix σ σ (MvPolynomial σ R)} (hA : A * F.Jacobian = 1) (i k : σ) :
    vf A i (F k) = if i = k then 1 else 0 := by
  rw [vf_apply, ← Matrix.one_apply, ← hA, Matrix.mul_apply]
  rfl
theorem vf_comm {A : Matrix σ σ (MvPolynomial σ R)} (hA : A * F.Jacobian = 1)
    (hA' : F.Jacobian * A = 1) (i l m : σ) : vf A i (A l m) = vf A l (A i m) := by
  set E := ⁅vf A i, vf A l⁆ with hE
  have hEF : ∀ k, E (F k) = 0 := by
    intro k
    rw [hE, Derivation.commutator_apply, vf_F F hA, vf_F F hA]
    split_ifs <;> simp
  -- the row vector of values of `E` on the variables is killed by the Jacobian
  have hrow : Matrix.vecMul (fun m => E (X m)) F.Jacobian = 0 := by
    funext k
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hEF k, derivation_eq_sum E (F k)]
    rfl
  have hzero : (fun m => E (X m)) = 0 := by
    rw [← Matrix.vecMul_one (fun m => E (X m)), ← hA', ← Matrix.vecMul_vecMul, hrow,
      Matrix.zero_vecMul]
  have := congrFun hzero m
  rw [hE, Derivation.commutator_apply, vf_X, vf_X] at this
  exact sub_eq_zero.mp this
omit [DecidableEq σ] in
/-- Moving `Σ_j ι (c j) * y j` past a polynomial in the positions. -/
theorem sum_mul_ι (c : σ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    (∑ j, ι R σ (c j) * y R j) * ι R σ p =
      ι R σ p * (∑ j, ι R σ (c j) * y R j) - ι R σ (∑ j, c j * pderiv j p) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, y_mul_ι, mul_sub, ← mul_assoc, (ι_commute (c j) p).eq, mul_assoc, map_mul]
variable {F}
omit [DecidableEq σ] in
/-- Where `bcw` sends the generators. -/
noncomputable def bcwGen (A : Matrix σ σ (MvPolynomial σ R)) : σ ⊕ σ → WeylAlgebra R σ
  | Sum.inl k => ι R σ (F k)
  | Sum.inr i => ∑ j, ι R σ (A i j) * y R j
omit [DecidableEq σ] in
theorem bcwGen_inr_mul (A : Matrix σ σ (MvPolynomial σ R)) (i l : σ) :
    bcwGen (F := F) A (Sum.inr i) * bcwGen (F := F) A (Sum.inr l) =
      (∑ b, ∑ a, ι R σ (A l b * A i a) * (y R a * y R b)) -
        ∑ b, ι R σ (vf A i (A l b)) * y R b := by
  simp only [bcwGen]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, sum_mul_ι, sub_mul, vf_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, mul_assoc, mul_assoc, mul_assoc]
noncomputable def bcw (hJ : IsUnit F.Jacobian.det) : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (bcwGen (F := F) F.Jacobian⁻¹), by
    have hA : F.Jacobian⁻¹ * F.Jacobian = 1 := Matrix.nonsing_inv_mul _ hJ
    have hA' : F.Jacobian * F.Jacobian⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJ
    rintro _ _ ⟨⟩
    · rename_i k k'
      simp only [map_mul, FreeAlgebra.lift_ι_apply, bcwGen]
      exact (ι_commute _ _).eq
    · rename_i i l
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [bcwGen_inr_mul, bcwGen_inr_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        exact congrArg₂ (· * ·) (congrArg _ (mul_comm _ _)) (y_commute R b a).eq
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [vf_comm F hA hA']
    · rename_i k i hki
      simp only [map_mul, FreeAlgebra.lift_ι_apply, bcwGen]
      rw [sum_mul_ι, ← vf_apply, vf_F F hA]
      simp [Ne.symm hki]
    · rename_i k
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, bcwGen]
      rw [sum_mul_ι, ← vf_apply, vf_F F hA]
      simp⟩
end WeylAlgebra


