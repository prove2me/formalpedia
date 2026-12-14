-- Prove2me | solution 1 for SemisimpleQFT.corollary_2_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:02:28.336113+00:00
-- url     : https://prove2.me/submissions/d475661f-2a4a-433b-936f-fbba0bbcc014

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_335dc84b

variable {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J] [DecidableEq J]

open scoped Classical in
lemma sum_Idx {M : Type*} [AddCommMonoid M] (F : FourierData A Λ J) (g : J → J → M) :
    ∑ p : F.Idx, g p.row p.col = ∑ i, ∑ j, if F.lab i = F.lab j then g i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j => if F.lab i = F.lab j then g i j else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun q : J × J => g q.1 q.2)).symm

lemma rep_EI (F : FourierData A Λ J) (p : F.Idx) :
    F.rep (F.EI p) = Matrix.single p.row p.col (1 : ℂ) :=
  F.rep_E (i := p.row) (j := p.col) p.2

/-- coordinates in the Fourier basis -/
noncomputable def coordEquiv (F : FourierData A Λ J) : A ≃ₗ[ℂ] (F.Idx → ℂ) where
  toFun x := fun p => F.rep x p.row p.col
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp
  invFun c := ∑ p, c p • F.EI p
  left_inv x := by
    classical
    apply F.rep_injective
    simp only [map_sum, map_smul, rep_EI]
    rw [sum_Idx F (fun i j => F.rep x i j • Matrix.single i j (1 : ℂ))]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (F.rep x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [F.rep_block x i j h, Matrix.single_zero]
  right_inv c := by
    funext p
    simp only [map_sum, map_smul, rep_EI, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact hqp (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ p) h

noncomputable def fbasis (F : FourierData A Λ J) : Module.Basis F.Idx ℂ A :=
  Module.Basis.ofEquivFun (coordEquiv F)

lemma fbasis_repr (F : FourierData A Λ J) (x : A) (p : F.Idx) :
    (fbasis F).repr x p = F.rep x p.row p.col := rfl

lemma fbasis_apply (F : FourierData A Λ J) (p : F.Idx) : fbasis F p = F.EI p := by
  rw [fbasis, Module.Basis.coe_ofEquivFun]
  simp [coordEquiv, Pi.single_apply]

lemma regTrace_eq_Idx (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ p : F.Idx, F.rep z p.row p.row := by
  unfold regTrace
  rw [LinearMap.trace_eq_matrix_trace ℂ (fbasis F)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, fbasis_repr,
    LinearMap.mulLeft_apply, map_mul, fbasis_apply, rep_EI]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_single_apply_same, mul_one]

lemma regTrace_eq (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ m : J, (F.dim (F.lab m) : ℂ) * F.rep z m m := by
  classical
  rw [regTrace_eq_Idx F z, sum_Idx F (fun i _ => F.rep z i i)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [FourierData.dim, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext j
  simp [eq_comm]

lemma regTrace_mul_E (F : FourierData A Λ J) {i j : J} (h : F.lab i = F.lab j) (y : A) :
    regTrace A (y * F.E i j) = (F.dim (F.lab i) : ℂ) * F.rep y j i := by
  rw [regTrace_eq F, map_mul, F.rep_E h, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, h]
  · intro m _ hmj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hmj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable def regTraceLin (A : Type*) [Ring A] [Algebra ℂ A] : A →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ A).comp (LinearMap.mul ℂ A)

lemma regTraceLin_apply (z : A) : regTraceLin A z = regTrace A z := rfl

lemma repr_eq_of_isRegDual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ A)
    (bs : ι → A) (hbs : IsRegDual b bs) (x : A) (a : ι) :
    b.repr x a = regTrace A (bs a * x) := by
  have hbs' : ∀ i j, regTrace A (bs i * b j) = if i = j then 1 else 0 := hbs
  conv_rhs => rw [← b.sum_repr x]
  rw [← regTraceLin_apply, Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, regTraceLin_apply, hbs']
  simp

lemma formula {ι : Type*} [Fintype ι] [DecidableEq ι] (F : FourierData A Λ J)
    (b : Module.Basis ι ℂ A) (bs : ι → A) (hbs : IsRegDual b bs) (i j : J)
    (hij : F.lab i = F.lab j) :
    F.E i j = (F.dim (F.lab i) : ℂ) • ∑ a : ι, F.rep (bs a) j i • b a := by
  conv_lhs => rw [← b.sum_repr (F.E i j)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [repr_eq_of_isRegDual b bs hbs, regTrace_mul_E F hij, smul_smul]

end P2M_335dc84b

theorem solution {A : Type*} [Ring A] [Algebra ℂ A] {Λ J ι : Type*}
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) (bs : ι → A) (hbs : IsRegDual b bs)
    (i j k l : J) (hij : F.lab i = F.lab j) (hkl : F.lab k = F.lab l) :
    (F.dim (F.lab i) : ℂ) * ∑ a : ι, F.rep (bs a) j i * F.rep (b a) k l =
      if i = k ∧ j = l then 1 else 0 := by
  have h := congrArg (fun x => F.rep x k l) (P2M_335dc84b.formula F b bs hbs i j hij)
  simp only [F.rep_E hij, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul] at h
  rw [Matrix.single_apply] at h
  exact h.symm
