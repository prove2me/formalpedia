-- Prove2me | solution 1 for DepthOneCSS.refined_criterion
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:26:01.081437+00:00
-- url     : https://prove2.me/submissions/e1adac17-0ecb-4d5f-ab34-42939baccbc5

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_2f738100

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma bvec_add_self (v : BVec ι) : v + v = 0 := by
  funext i; simp [CharTwo.add_self_eq_zero]

lemma bvec_add_add_cancel (x v : BVec ι) : x + v + v = x := by
  rw [add_assoc, bvec_add_self, add_zero]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma pauliX_mulVec (a : BVec ι) (ψ : Vec ι) : pauliX a *ᵥ ψ = fun x => ψ (x + a) := by
  funext x
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ y : BVec ι, (x = y + a) ↔ (y = x + a) := by
    intro y; constructor <;> intro h <;> subst h <;> simp [bvec_add_add_cancel]
  simp only [this]
  simp

lemma pauliZ_mulVec (b : BVec ι) (ψ : Vec ι) :
    pauliZ b *ᵥ ψ = fun x => (-1 : ℂ) ^ (b ⬝ᵥ x).val * ψ x := by
  funext x
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp only [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

lemma code_inv {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {g : BVec ι} (hg : g ∈ C.SX)
    (x : BVec ι) : ψ (x + g) = ψ x := by
  have := congrFun (((mem_codeSpace C ψ).mp hψ).1 g hg) x
  rw [pauliX_mulVec] at this
  exact this

lemma neg_one_pow_val (z : ZMod 2) : (-1 : ℂ) ^ z.val = if z = 0 then 1 else -1 := by
  rcases zmod2_cases z with h | h <;> subst h <;> simp [ZMod.val_one]

lemma code_sign {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {h : BVec ι} (hh : h ∈ C.SZ)
    (x : BVec ι) : (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x := by
  have := congrFun (((mem_codeSpace C ψ).mp hψ).2 h hh) x
  rw [pauliZ_mulVec] at this
  exact this

lemma code_zero {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push_neg at hx
  obtain ⟨h, hh, hne⟩ := hx
  have := code_sign hψ hh x
  rw [neg_one_pow_val, if_neg hne] at this
  have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -this
  simpa using h2

lemma val_add_eq (a b : ZMod 2) : (a + b).val = (a.val + b.val) % 2 := by
  fin_cases a <;> fin_cases b <;> rfl

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [val_add_eq, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma pauliZ_pauliX_comm_iff (a b : BVec ι) :
    pauliZ b * pauliX a = pauliX a * pauliZ b ↔ b ⬝ᵥ a = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h a) 0
    simp only [pauliZ, pauliX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      zero_add, if_true, mul_one, dotProduct_zero, ZMod.val_zero, pow_zero] at this
    by_contra hne
    rw [neg_one_pow_val, if_neg hne] at this
    norm_num at this
  · intro h
    ext x y
    simp only [pauliZ, pauliX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hxy : x = y + a
    · subst hxy
      simp [dotProduct_add, h]
    · simp [hxy]

/-- The scalar `1/√2`. -/
noncomputable abbrev rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma sqrtX_mulVec (L : Finset ι) (g : Vec ι) (x : BVec ι) :
    (sqrtXParity L *ᵥ g) x = rr * (g x - I * g (x + ind L)) := by
  unfold sqrtXParity
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    pauliX_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- Multiplication by a function invariant under all the shifts `ind (L j)` commutes with the
layer of `√X` rotations. -/
lemma prod_sqrtX_mul_fun {n : ℕ} (L : Fin n → Finset ι) (g : BVec ι → ℂ)
    (hg : ∀ j x, g (x + ind (L j)) = g x) (φ : Vec ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (fun x => g x * φ x) =
      fun x => g x * ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ φ) x := by
  induction n generalizing φ with
  | zero => funext x; simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih (fun j => L j.succ) (fun j x => hg j.succ x)]
    funext x
    rw [sqrtX_mulVec, sqrtX_mulVec, hg 0 x]
    ring

lemma permOp_equiv_mulVec (e : BVec ι ≃ BVec ι) (φ : Vec ι) (x : BVec ι) :
    (permOp e *ᵥ φ) x = φ (e.symm x) := by
  simp only [permOp, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ y, (x = e y) ↔ (y = e.symm x) := fun y => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma permOp_mul' (f g : BVec ι → BVec ι) : permOp f * permOp g = permOp (f ∘ g) := by
  ext x y
  simp [Matrix.mul_apply, permOp]

lemma permOp_mul_apply (e : BVec ι ≃ BVec ι) (A : Op ι) (x z : BVec ι) :
    (permOp e * A) x z = A (e.symm x) z := by
  rw [Matrix.mul_apply]
  simp only [permOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ w, (x = e w) ↔ (w = e.symm x) := fun w => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma mul_permOp_conj_apply (e : BVec ι ≃ BVec ι) (A : Op ι) (x y : BVec ι) :
    (A * (permOp e)ᴴ) x y = A x (e.symm y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  have : ∀ z, (y = e z) ↔ (z = e.symm y) := fun z => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma conj_perm (e : BVec ι ≃ BVec ι) (A : Op ι) :
    permOp e * A * (permOp e)ᴴ = Matrix.of fun x y => A (e.symm x) (e.symm y) := by
  ext x y
  rw [mul_permOp_conj_apply, permOp_mul_apply, Matrix.of_apply]


lemma pauliX_mulVec_apply (a : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX a *ᵥ ψ) x = ψ (x + a) := by rw [pauliX_mulVec]

lemma pauliZ_mulVec_apply (b : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ b *ᵥ ψ) x = (-1 : ℂ) ^ (b ⬝ᵥ x).val * ψ x := by rw [pauliZ_mulVec]

lemma pauliX_mul (a b : BVec ι) : pauliX a * pauliX b = pauliX (a + b) := by
  ext x y
  simp only [pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (y + b)]
  · simp only [if_true]
    congr 1
    apply propext
    rw [add_assoc, add_comm b a]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliX_zero : (pauliX (0 : BVec ι)) = 1 := by
  ext x y
  simp [pauliX, Matrix.one_apply]

lemma pauliZ_mul (a b : BVec ι) : pauliZ a * pauliZ b = pauliZ (a + b) := by
  unfold pauliZ
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [add_dotProduct, neg_one_pow_val_add]

lemma pauliZ_zero : pauliZ (0 : BVec ι) = 1 := by
  unfold pauliZ
  simp

lemma pauliZ_mul_self (b : BVec ι) : pauliZ b * pauliZ b = 1 := by
  rw [pauliZ_mul, bvec_add_self, pauliZ_zero]

lemma pauliX_conjTranspose (a : BVec ι) : (pauliX a)ᴴ = pauliX a := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliX, Matrix.of_apply]
  have : (y = x + a) ↔ (x = y + a) := by
    constructor <;> intro h <;> subst h <;> simp [bvec_add_add_cancel]
  by_cases h : x = y + a
  · rw [if_pos (this.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

lemma rr_mul_rr : rr * rr = 1 / 2 := by
  simp only [rr]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

lemma sqrtX_conjTranspose (L : Finset ι) :
    (sqrtXParity L)ᴴ = rr • (1 + I • pauliX (ind L)) := by
  unfold sqrtXParity
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, pauliX_conjTranspose]
  have h1 : star rr = rr := Complex.conj_ofReal _
  have h2 : star I = -I := Complex.conj_I
  rw [h1, h2, neg_smul, sub_neg_eq_add]

lemma sqrtXH_mulVec (L : Finset ι) (g : Vec ι) (x : BVec ι) :
    ((sqrtXParity L)ᴴ *ᵥ g) x = rr * (g x + I * g (x + ind L)) := by
  rw [sqrtX_conjTranspose, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, pauliX_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]

lemma sqrtX_mul_H (L : Finset ι) : sqrtXParity L * (sqrtXParity L)ᴴ = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro φ
  funext x
  rw [← Matrix.mulVec_mulVec, sqrtX_mulVec, sqrtXH_mulVec, sqrtXH_mulVec, Matrix.one_mulVec,
    bvec_add_add_cancel]
  linear_combination (2 * φ x) * rr_mul_rr - (rr * rr * φ x) * Complex.I_mul_I

lemma sqrtXH_mul (L : Finset ι) : (sqrtXParity L)ᴴ * sqrtXParity L = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro φ
  funext x
  rw [← Matrix.mulVec_mulVec, sqrtXH_mulVec, sqrtX_mulVec, sqrtX_mulVec, Matrix.one_mulVec,
    bvec_add_add_cancel]
  linear_combination (2 * φ x) * rr_mul_rr - (rr * rr * φ x) * Complex.I_mul_I

lemma pauliX_comm_sqrtX (c : BVec ι) (L : Finset ι) :
    pauliX c * sqrtXParity L = sqrtXParity L * pauliX c := by
  rw [Matrix.ext_iff_mulVec]
  intro φ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_apply, sqrtX_mulVec,
    sqrtX_mulVec, pauliX_mulVec_apply, pauliX_mulVec_apply, add_right_comm]

lemma pauliX_comm_sqrtXH (c : BVec ι) (L : Finset ι) :
    pauliX c * (sqrtXParity L)ᴴ = (sqrtXParity L)ᴴ * pauliX c := by
  rw [Matrix.ext_iff_mulVec]
  intro φ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_apply, sqrtXH_mulVec,
    sqrtXH_mulVec, pauliX_mulVec_apply, pauliX_mulVec_apply, add_right_comm]

lemma sqrtX_conj_pauliZ (L : Finset ι) (b : BVec ι) :
    sqrtXParity L * pauliZ b * (sqrtXParity L)ᴴ =
      I ^ (b ⬝ᵥ ind L).val • (pauliZ b * pauliX ((b ⬝ᵥ ind L) • ind L)) := by
  rw [Matrix.ext_iff_mulVec]
  intro φ
  funext x
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    sqrtX_mulVec, sqrtXH_mulVec, pauliZ_mulVec_apply, pauliX_mulVec_apply, bvec_add_add_cancel]
  rw [dotProduct_add, neg_one_pow_val_add]
  rcases zmod2_cases (b ⬝ᵥ ind L) with h | h
  · rw [h]
    simp only [ZMod.val_zero, pow_zero, zero_smul, add_zero, mul_one, one_mul]
    linear_combination (2 * (-1 : ℂ) ^ (b ⬝ᵥ x).val * φ x) * rr_mul_rr -
      ((-1 : ℂ) ^ (b ⬝ᵥ x).val * rr * rr * φ x) * Complex.I_mul_I
  · rw [h]
    have hv : (1 : ZMod 2).val = 1 := rfl
    simp only [hv, pow_one, one_smul]
    linear_combination ((-1 : ℂ) ^ (b ⬝ᵥ x).val * rr * rr * φ x) * Complex.I_mul_I +
      (2 * (-1 : ℂ) ^ (b ⬝ᵥ x).val * I * φ (x + ind L)) * rr_mul_rr

lemma sqrtX_mem_unitary (L : Finset ι) : sqrtXParity L ∈ unitary (Op ι) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨sqrtXH_mul L, sqrtX_mul_H L⟩

lemma prod_mem_unitary {n : ℕ} (L : Fin n → Finset ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod ∈ unitary (Op ι) := by
  apply Submonoid.list_prod_mem
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨j, rfl⟩ := hy
  exact sqrtX_mem_unitary (L j)

lemma prod_mul_H {n : ℕ} (L : Fin n → Finset ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod *
      ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem (prod_mem_unitary L)

lemma prod_H_mul {n : ℕ} (L : Fin n → Finset ι) :
    ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ *
      (List.ofFn fun j => sqrtXParity (L j)).prod = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem (prod_mem_unitary L)

lemma pauliX_comm_prod {n : ℕ} (L : Fin n → Finset ι) (c : BVec ι) :
    Commute (pauliX c) (List.ofFn fun j => sqrtXParity (L j)).prod := by
  apply Commute.list_prod_right
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨j, rfl⟩ := hy
  exact pauliX_comm_sqrtX c (L j)

/-- Number of rotation generators anticommuting with `Z(b)`. -/
def cntS {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) : ℕ := ∑ j, (b ⬝ᵥ ind (L j)).val

/-- Sum of the supports of the rotation generators anticommuting with `Z(b)`. -/
def cvS {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) : BVec ι := ∑ j, (b ⬝ᵥ ind (L j)) • ind (L j)

lemma conj_prod {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b *
        ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ =
      I ^ cntS L b • (pauliZ b * pauliX (cvS L b)) := by
  induction n with
  | zero => simp [cntS, cvS, pauliX_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul]
    have e1 : sqrtXParity (L 0) * (List.ofFn fun j : Fin n => sqrtXParity (L j.succ)).prod *
        pauliZ b * (((List.ofFn fun j : Fin n => sqrtXParity (L j.succ)).prod)ᴴ *
          (sqrtXParity (L 0))ᴴ) =
        sqrtXParity (L 0) * ((List.ofFn fun j : Fin n => sqrtXParity (L j.succ)).prod * pauliZ b *
          ((List.ofFn fun j : Fin n => sqrtXParity (L j.succ)).prod)ᴴ) * (sqrtXParity (L 0))ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e1, ih (fun j => L j.succ), mul_smul_comm, smul_mul_assoc]
    have e2 : sqrtXParity (L 0) * (pauliZ b * pauliX (cvS (fun j => L j.succ) b)) *
        (sqrtXParity (L 0))ᴴ =
        (sqrtXParity (L 0) * pauliZ b * (sqrtXParity (L 0))ᴴ) *
          pauliX (cvS (fun j => L j.succ) b) := by
      simp only [Matrix.mul_assoc]
      rw [pauliX_comm_sqrtXH]
    have hcnt : cntS L b = cntS (fun j => L j.succ) b + (b ⬝ᵥ ind (L 0)).val := by
      simp only [cntS, Fin.sum_univ_succ]
      ring
    have hcv : cvS L b = (b ⬝ᵥ ind (L 0)) • ind (L 0) + cvS (fun j => L j.succ) b := by
      simp only [cvS, Fin.sum_univ_succ]
    rw [e2, sqrtX_conj_pauliZ, smul_mul_assoc, smul_smul, Matrix.mul_assoc, pauliX_mul, ← pow_add,
      hcnt, hcv]

lemma list_prod_smul_pauliX {α : Type*} (l : List α) (a : α → BVec ι) :
    (l.map fun i => I • pauliX (a i)).prod = I ^ l.length • pauliX (l.map a).sum := by
  induction l with
  | nil => simp [pauliX_zero]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.map_cons, List.sum_cons,
      smul_mul_smul, pauliX_mul, pow_succ']

lemma finRange_filter_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] {M : Type*}
    [AddCommMonoid M] (f : Fin n → M) :
    (((List.finRange n).filter (fun i => p i)).map f).sum = ∑ i ∈ univ.filter p, f i := by
  rw [Finset.sum, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

lemma finRange_filter_length {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun i => p i)).length = (univ.filter p).card := by
  rw [Finset.card, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

/-- The product `∏_{j ∈ A} (i X(L_j))` over the generators anticommuting with `Z(b)`. -/
def Yp {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) : Op ι :=
  (((List.finRange n).filter fun j => b ⬝ᵥ ind (L j) = 1).map fun j => I • pauliX (ind (L j))).prod

lemma Yp_eq {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) :
    Yp L b = I ^ cntS L b • pauliX (cvS L b) := by
  rw [Yp, list_prod_smul_pauliX, finRange_filter_length, finRange_filter_sum]
  have h1 : (univ.filter fun j => b ⬝ᵥ ind (L j) = 1).card = cntS L b := by
    rw [Finset.card_filter]
    unfold cntS
    apply Finset.sum_congr rfl
    intro j _
    rcases zmod2_cases (b ⬝ᵥ ind (L j)) with h | h <;> rw [h] <;> rfl
  have h2 : ∑ j ∈ univ.filter (fun j => b ⬝ᵥ ind (L j) = 1), ind (L j) = cvS L b := by
    rw [Finset.sum_filter]
    unfold cvS
    apply Finset.sum_congr rfl
    intro j _
    rcases zmod2_cases (b ⬝ᵥ ind (L j)) with h | h <;> rw [h] <;> simp
  rw [h1, h2]

lemma R1 {n : ℕ} (L : Fin n → Finset ι) (b : BVec ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b *
        ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ = pauliZ b * Yp L b := by
  rw [conj_prod, Yp_eq, mul_smul_comm]

lemma pauliX_smul_inj {k : ℕ} {c g : BVec ι} (h : I ^ k • pauliX c = pauliX g) :
    c = g ∧ I ^ k = 1 := by
  have := congrFun (congrFun h c) 0
  simp only [Matrix.smul_apply, pauliX, Matrix.of_apply, zero_add, if_true, smul_eq_mul,
    mul_one] at this
  by_cases hcg : c = g
  · rw [if_pos hcg] at this; exact ⟨hcg, this⟩
  · rw [if_neg hcg] at this; exact absurd this (pow_ne_zero _ Complex.I_ne_zero)

lemma ind_mem (C : CSSCode ι) (hC : C.IsValid) :
    (open Classical in fun u => if u ∈ C.SX then (1 : ℂ) else 0) ∈ codeSpace C := by
  classical
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext u
    simp only [Submodule.add_mem_iff_left _ hg]
  · rw [pauliZ_mulVec]
    funext u
    by_cases hu : u ∈ C.SX
    · have h0 : h ⬝ᵥ u = 0 := (mem_perp _ _).mp (hC hu) h hh
      simp [hu, h0]
    · simp [hu]

lemma GL1 {n : ℕ} (L : Fin n → Finset ι) (C : CSSCode ι) (hC : C.IsValid)
    (hP : ∀ ψ ∈ codeSpace C, (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ codeSpace C)
    {b : BVec ι} (hb : b ∈ C.SZ) : I ^ cntS L b = 1 ∧ cvS L b ∈ C.SX := by
  obtain ⟨ψ0, hψ0def⟩ : ∃ ψ0 : Vec ι,
      ψ0 = (open Classical in fun u => if u ∈ C.SX then (1 : ℂ) else 0) := ⟨_, rfl⟩
  have hψ0 : ψ0 ∈ codeSpace C := hψ0def ▸ ind_mem C hC
  have hconj := conj_prod L b
  have hHP := prod_H_mul L
  have hcomm := (pauliX_comm_prod L (cvS L b)).eq
  obtain ⟨P, hPdef⟩ : ∃ P, P = (List.ofFn fun j => sqrtXParity (L j)).prod := ⟨_, rfl⟩
  rw [← hPdef] at hconj hHP hcomm hP
  have hψ1 := hP ψ0 hψ0
  have hZ0 : pauliZ b *ᵥ ψ0 = ψ0 := ((mem_codeSpace C ψ0).mp hψ0).2 b hb
  have hZ1 : pauliZ b *ᵥ (P *ᵥ ψ0) = P *ᵥ ψ0 := ((mem_codeSpace C _).mp hψ1).2 b hb
  have h1 : (P * pauliZ b * Pᴴ) *ᵥ (P *ᵥ ψ0) = P *ᵥ ψ0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * pauliZ b), hHP, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hZ0]
  rw [hconj, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h1
  have hZZ : ∀ w : Vec ι, pauliZ b *ᵥ (pauliZ b *ᵥ w) = w := by
    intro w; rw [Matrix.mulVec_mulVec, pauliZ_mul_self, Matrix.one_mulVec]
  have h2 : I ^ cntS L b • (pauliX (cvS L b) *ᵥ (P *ᵥ ψ0)) = P *ᵥ ψ0 := by
    have := congrArg (fun v => pauliZ b *ᵥ v) h1
    simp only [Matrix.mulVec_smul, hZZ, hZ1] at this
    exact this
  have h3 : P *ᵥ (I ^ cntS L b • (pauliX (cvS L b) *ᵥ ψ0)) = P *ᵥ ψ0 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]
    exact h2
  have h4 : I ^ cntS L b • (pauliX (cvS L b) *ᵥ ψ0) = ψ0 := by
    have := congrArg (fun v => Pᴴ *ᵥ v) h3
    simp only [Matrix.mulVec_mulVec, hHP, Matrix.one_mulVec] at this
    exact this
  have h5 := congrFun h4 0
  rw [Pi.smul_apply, pauliX_mulVec_apply, zero_add, smul_eq_mul] at h5
  subst hψ0def
  simp only at h5
  rw [if_pos C.SX.zero_mem] at h5
  by_cases hc : cvS L b ∈ C.SX
  · rw [if_pos hc, mul_one] at h5; exact ⟨h5, hc⟩
  · rw [if_neg hc, mul_zero] at h5; exact absurd h5 zero_ne_one

lemma GL1' {n : ℕ} (L : Fin n → Finset ι) (C : CSSCode ι) (hC : C.IsValid)
    (hP : ∀ ψ ∈ codeSpace C, (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ codeSpace C)
    {b : BVec ι} (hb : b ∈ C.SZ) : ∃ g ∈ C.SX, Yp L b = pauliX g := by
  obtain ⟨h1, h2⟩ := GL1 L C hC hP hb
  exact ⟨cvS L b, h2, by rw [Yp_eq, h1, one_smul]⟩

lemma GL2 {n : ℕ} (L : Fin n → Finset ι) (C : CSSCode ι)
    (h : ∀ b ∈ C.SZ, ∃ g ∈ C.SX, Yp L b = pauliX g) :
    ∀ ψ ∈ codeSpace C, (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ codeSpace C := by
  intro ψ hψ
  rw [mem_codeSpace] at hψ ⊢
  refine ⟨fun g hg => ?_, fun b hb => ?_⟩
  · rw [Matrix.mulVec_mulVec, (pauliX_comm_prod L g).eq, ← Matrix.mulVec_mulVec, hψ.1 g hg]
  · obtain ⟨g, hg, hY⟩ := h b hb
    have hconj := R1 L b
    rw [hY] at hconj
    have hPZ : (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b =
        pauliZ b * pauliX g * (List.ofFn fun j => sqrtXParity (L j)).prod := by
      rw [← hconj, Matrix.mul_assoc ((List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b),
        prod_H_mul, Matrix.mul_one]
    have e1 : pauliX g *ᵥ ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ) =
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ := by
      rw [Matrix.mulVec_mulVec, (pauliX_comm_prod L g).eq, ← Matrix.mulVec_mulVec, hψ.1 g hg]
    calc pauliZ b *ᵥ ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ)
        = pauliZ b *ᵥ (pauliX g *ᵥ ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ)) := by
          rw [e1]
      _ = (pauliZ b * pauliX g * (List.ofFn fun j => sqrtXParity (L j)).prod) *ᵥ ψ := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b) *ᵥ ψ := by rw [hPZ]
      _ = (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ := by
          rw [← Matrix.mulVec_mulVec, hψ.2 b hb]

lemma cvS_symm {n : ℕ} (L : Fin n → Finset ι) (b b' : BVec ι) :
    b' ⬝ᵥ cvS L b = b ⬝ᵥ cvS L b' := by
  simp only [cvS, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma good_add {n : ℕ} (L : Fin n → Finset ι) (C : CSSCode ι) (hC : C.IsValid) {b b' : BVec ι}
    (hb' : b' ∈ C.SZ) (h1 : ∃ g ∈ C.SX, Yp L b = pauliX g)
    (h2 : ∃ g ∈ C.SX, Yp L b' = pauliX g) :
    ∃ g ∈ C.SX, Yp L (b + b') = pauliX g := by
  obtain ⟨g, hg, hY⟩ := h1
  obtain ⟨g', hg', hY'⟩ := h2
  refine ⟨g + g', C.SX.add_mem hg hg', ?_⟩
  have hc1 := R1 L b
  have hc2 := R1 L b'
  have hc3 := R1 L (b + b')
  rw [hY] at hc1
  rw [hY'] at hc2
  have hcomm : pauliZ b' * pauliX g = pauliX g * pauliZ b' :=
    (pauliZ_pauliX_comm_iff g b').mpr ((mem_perp _ _).mp (hC hg) b' hb')
  have hHP := prod_H_mul L
  have hprod : (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ (b + b') *
      ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ =
      ((List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b *
        ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ) *
      ((List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b' *
        ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ) := by
    rw [← pauliZ_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ
      ((List.ofFn fun j => sqrtXParity (L j)).prod), hHP, Matrix.one_mul]
  rw [hc3, hc1, hc2] at hprod
  have key : pauliZ (b + b') * Yp L (b + b') = pauliZ (b + b') * pauliX (g + g') := by
    rw [hprod, ← pauliZ_mul, ← pauliX_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pauliX g) (pauliZ b'), ← hcomm, Matrix.mul_assoc]
  have := congrArg (fun A => pauliZ (b + b') * A) key
  simp only [← Matrix.mul_assoc, pauliZ_mul_self, Matrix.one_mul] at this
  exact this

end General

section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma matE_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (a : BVec σ)
    (u : BVec κ) :
    matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u) := by
  unfold matE joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
  · rw [Matrix.one_mulVec]

lemma matEinvT_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (z : BVec σ)
    (y : BVec κ) :
    matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y) := by
  unfold matEinvT joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.one_mulVec]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma mat_add_self {m n : Type*} (A : Matrix m n (ZMod 2)) : A + A = 0 := by
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _

lemma FT_mul_E (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matEinvT M N)ᵀ * matE M N = 1 := by
  unfold matEinvT matE
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_mul]
  rw [← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, add_assoc, mat_add_self, add_zero]
  · rw [Matrix.one_mul, Matrix.mul_one, mat_add_self]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      mat_add_self]
  · rw [Matrix.mul_one, add_comm (1 : Matrix κ κ (ZMod 2)), ← add_assoc, mat_add_self, zero_add]

lemma E_mul_FT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matE M N * (matEinvT M N)ᵀ = 1 := mul_eq_one_comm.mp (FT_mul_E M N)

def eW (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : BVec (σ ⊕ κ) ≃ BVec (σ ⊕ κ) where
  toFun x := matE M N *ᵥ x
  invFun y := (matEinvT M N)ᵀ *ᵥ y
  left_inv x := by simp only [Matrix.mulVec_mulVec, FT_mul_E, Matrix.one_mulVec]
  right_inv y := by simp only [Matrix.mulVec_mulVec, E_mul_FT, Matrix.one_mulVec]

lemma opW_eq (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    opW M N = permOp (eW M N) := by
  unfold opW opU opV
  rw [permOp_mul']
  congr 1
  funext x
  show uMap M (vMap N x) = matE M N *ᵥ x
  have hx : x = joinVec (seedPart x) (kernelPart x) := (joinVec_parts x).symm
  calc uMap M (vMap N x) = joinVec (seedPart x + M *ᵥ (kernelPart x + N *ᵥ seedPart x))
        (kernelPart x + N *ᵥ seedPart x) := rfl
    _ = matE M N *ᵥ joinVec (seedPart x) (kernelPart x) := by
        rw [matE_mulVec_join, add_comm (kernelPart x)]
    _ = matE M N *ᵥ x := by rw [← hx]

lemma conj_pauliZ (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opW M N * pauliZ v * (opW M N)ᴴ = pauliZ (matEinvT M N *ᵥ v) := by
  rw [opW_eq, conj_perm]
  ext x y
  simp only [Matrix.of_apply, pauliZ, Matrix.diagonal_apply]
  have h1 : (eW M N).symm x = (eW M N).symm y ↔ x = y := (eW M N).symm.injective.eq_iff
  have h2 : v ⬝ᵥ (eW M N).symm x = (matEinvT M N *ᵥ v) ⬝ᵥ x := by
    show v ⬝ᵥ ((matEinvT M N)ᵀ *ᵥ x) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  by_cases h : x = y
  · rw [if_pos (h1.mpr h), if_pos h, h2]
  · rw [if_neg (fun h' => h (h1.mp h')), if_neg h]

lemma opW_mulVec (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (φ : Vec (σ ⊕ κ))
    (x : BVec (σ ⊕ κ)) : (opW M N *ᵥ φ) x = φ ((matEinvT M N)ᵀ *ᵥ x) := by
  rw [opW_eq, permOp_equiv_mulVec]; rfl

lemma inrVec_dot (y : BVec κ) (w : BVec (σ ⊕ κ)) :
    (inrVec y : BVec (σ ⊕ κ)) ⬝ᵥ w = y ⬝ᵥ kernelPart w := by
  simp [inrVec, joinVec, dotProduct, Fintype.sum_sum_type, kernelPart]

/-- The decomposition of a code vector of `S ⊗ K` for a stabilizer state `K`. -/
lemma decomp (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState) {φ : Vec (σ ⊕ κ)}
    (hφ : φ ∈ codeSpace (S.prod K)) :
    φ = tensorVec (fun s => φ (joinVec s 0)) (open Classical in fun u => if u ∈ K.SX then 1 else 0) := by
  classical
  funext z
  simp only [tensorVec]
  by_cases hz : (fun q => z (Sum.inr q)) ∈ K.SX
  · rw [if_pos hz, mul_one]
    have hmem : joinVec 0 (fun q => z (Sum.inr q)) ∈ (S.prod K).SX :=
      (mem_prodSub_join _ _ _ _).mpr ⟨S.SX.zero_mem, hz⟩
    have := code_inv hφ hmem (joinVec (fun i => z (Sum.inl i)) 0)
    rw [← this]
    congr 1
    funext j; cases j <;> simp [joinVec]
  · rw [if_neg hz, mul_zero]
    apply code_zero hφ
    intro hperp
    apply hz
    rw [hK0, mem_perp]
    intro y hy
    have := (mem_perp _ _).mp hperp (joinVec 0 y)
      ((mem_prodSub_join _ _ _ _).mpr ⟨S.SZ.zero_mem, hy⟩)
    rw [← joinVec_parts z, joinVec_dot, zero_dotProduct, zero_add] at this
    exact this

lemma seed_mem (S : CSSCode σ) (K : CSSCode κ) {φ : Vec (σ ⊕ κ)}
    (hφ : φ ∈ codeSpace (S.prod K)) : (fun s => φ (joinVec s 0)) ∈ codeSpace S := by
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext s
    have hmem : joinVec g 0 ∈ (S.prod K).SX :=
      (mem_prodSub_join _ _ _ _).mpr ⟨hg, K.SX.zero_mem⟩
    have := code_inv hφ hmem (joinVec s 0)
    rw [← this]
    congr 1
    funext j; cases j <;> simp [joinVec]
  · rw [pauliZ_mulVec]
    funext s
    have hmem : joinVec h 0 ∈ (S.prod K).SZ :=
      (mem_prodSub_join _ _ _ _).mpr ⟨hh, K.SZ.zero_mem⟩
    have := code_sign hφ hmem (joinVec s 0)
    rw [joinVec_dot, dotProduct_zero, add_zero] at this
    exact this

lemma indK_mem (K : CSSCode κ) (hK0 : K.IsStabilizerState) :
    (open Classical in fun u => if u ∈ K.SX then (1 : ℂ) else 0) ∈ codeSpace K := by
  classical
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext u
    simp only [Submodule.add_mem_iff_left _ hg]
  · rw [pauliZ_mulVec]
    funext u
    by_cases hu : u ∈ K.SX
    · have h0 : h ⬝ᵥ u = 0 := by
        have := hu
        rw [hK0, mem_perp] at this
        exact this h hh
      simp [hu, h0]
    · simp [hu]

lemma tensor_mem (S : CSSCode σ) (K : CSSCode κ) {ψ : Vec σ} {χ : Vec κ}
    (hψ : ψ ∈ codeSpace S) (hχ : χ ∈ codeSpace K) : tensorVec ψ χ ∈ codeSpace (S.prod K) := by
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext z
    have hg' := (mem_prodSub _ _ g).mp hg
    simp only [tensorVec, Pi.add_apply]
    rw [show (fun i => z (Sum.inl i) + g (Sum.inl i)) =
        (fun i => z (Sum.inl i)) + (fun i => g (Sum.inl i)) from rfl,
      show (fun q => z (Sum.inr q) + g (Sum.inr q)) =
        (fun q => z (Sum.inr q)) + (fun q => g (Sum.inr q)) from rfl,
      code_inv hψ hg'.1, code_inv hχ hg'.2]
  · rw [pauliZ_mulVec]
    funext z
    have hh' := (mem_prodSub _ _ h).mp hh
    simp only [tensorVec]
    rw [← joinVec_parts h, ← joinVec_parts z, joinVec_dot, neg_one_pow_val_add]
    simp only [joinVec, Sum.elim_inl, Sum.elim_inr]
    have e1 := code_sign hψ hh'.1 (fun i => z (Sum.inl i))
    have e2 := code_sign hχ hh'.2 (fun q => z (Sum.inr q))
    calc (-1 : ℂ) ^ ((fun i => h (Sum.inl i)) ⬝ᵥ fun i => z (Sum.inl i)).val *
          (-1 : ℂ) ^ ((fun q => h (Sum.inr q)) ⬝ᵥ fun q => z (Sum.inr q)).val *
          (ψ (fun i => z (Sum.inl i)) * χ (fun q => z (Sum.inr q)))
        = ((-1 : ℂ) ^ ((fun i => h (Sum.inl i)) ⬝ᵥ fun i => z (Sum.inl i)).val *
            ψ (fun i => z (Sum.inl i))) *
          ((-1 : ℂ) ^ ((fun q => h (Sum.inr q)) ⬝ᵥ fun q => z (Sum.inr q)).val *
            χ (fun q => z (Sum.inr q))) := by ring
      _ = _ := by rw [e1, e2]

lemma of_mulVec_apply {m l : Type*} [Fintype l] (f : m → l → ZMod 2) (v : l → ZMod 2) (j : m) :
    ((Matrix.of f) *ᵥ v) j = f j ⬝ᵥ v := rfl


lemma mem_coupledSZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = matEinvT M N *ᵥ joinVec z y := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma F_mul_ET (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matEinvT M N * (matE M N)ᵀ = 1 := by
  have := congrArg Matrix.transpose (E_mul_FT M N)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

lemma ET_mul_F (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matE M N)ᵀ * matEinvT M N = 1 := mul_eq_one_comm.mp (F_mul_ET M N)

lemma mem_map_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι))
    (A Ainv : Matrix ι ι (ZMod 2))
    (h1 : Ainv * A = 1) (h2 : A * Ainv = 1) (v : BVec ι) :
    v ∈ Y.map A.mulVecLin ↔ Ainv *ᵥ v ∈ Y := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; exact hx
  · intro h
    exact ⟨_, h, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩

lemma mulVec_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (ZMod 2)) (u v : BVec ι) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma mem_perp_map_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι))
    (A : Matrix ι ι (ZMod 2)) (v : BVec ι) :
    v ∈ perp (Y.map A.mulVecLin) ↔ Aᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h y hy
    rw [← mulVec_dot]
    exact h _ (Submodule.mem_map_of_mem hy)
  · intro h w hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    rw [Matrix.mulVecLin_apply, mulVec_dot]
    exact h y hy

lemma memQSX_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ (matEinvT M N)ᵀ *ᵥ v ∈ (S.prod K).SX :=
  mem_map_iff _ _ _ (FT_mul_E M N) (E_mul_FT M N) v

lemma perpQSZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SZ ↔ (matEinvT M N)ᵀ *ᵥ v ∈ perp (S.prod K).SZ :=
  mem_perp_map_iff _ _ v

lemma prod_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid) :
    (S.prod K).IsValid := by
  intro x hx
  rw [mem_perp]
  intro y hy
  have hx' := (mem_prodSub _ _ x).mp hx
  have hy' := (mem_prodSub _ _ y).mp hy
  have e1 : (fun i => y (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i)) = 0 := hS hx'.1 _ hy'.1
  have e2 : (fun q => y (Sum.inr q)) ⬝ᵥ (fun q => x (Sum.inr q)) = 0 := hK hx'.2 _ hy'.2
  rw [← joinVec_parts x, ← joinVec_parts y, joinVec_dot, e1, e2, add_zero]

lemma Q_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : (coupledCode S K M N).IsValid := by
  intro v hv
  rw [perpQSZ_iff]
  exact prod_valid S K hS hK ((memQSX_iff S K M N v).mp hv)

lemma permOp_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (e : BVec ι ≃ BVec ι) :
    (permOp e)ᴴ = permOp e.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  have : (y = e x) ↔ (x = e.symm y) := by rw [Equiv.eq_symm_apply]; exact eq_comm
  by_cases h : x = e.symm y
  · rw [if_pos (this.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

lemma permOp_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (permOp (id : BVec ι → BVec ι)) = 1 := by
  ext x y; simp [permOp, Matrix.one_apply]

lemma permOp_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (e : BVec ι ≃ BVec ι) :
    (permOp e)ᴴ * permOp e = 1 ∧ permOp e * (permOp e)ᴴ = 1 := by
  rw [permOp_conjTranspose, permOp_mul', permOp_mul', Equiv.symm_comp_self, Equiv.self_comp_symm,
    permOp_id]
  exact ⟨rfl, rfl⟩

lemma conj_pauliX (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opW M N * pauliX v * (opW M N)ᴴ = pauliX (matE M N *ᵥ v) := by
  rw [opW_eq, conj_perm]
  ext x y
  simp only [Matrix.of_apply, pauliX]
  have : (eW M N).symm x = (eW M N).symm y + v ↔ x = y + matE M N *ᵥ v := by
    show (matEinvT M N)ᵀ *ᵥ x = (matEinvT M N)ᵀ *ᵥ y + v ↔ _
    constructor
    · intro h
      have := congrArg (fun w => matE M N *ᵥ w) h
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, E_mul_FT, Matrix.one_mulVec] at this
      exact this
    · intro h
      rw [h, Matrix.mulVec_add, Matrix.mulVec_mulVec, FT_mul_E, Matrix.one_mulVec]
  by_cases h : x = y + matE M N *ᵥ v
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

lemma codeSpace_coupled (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) : codeSpace (coupledCode S K M N) = coupledSpace S K M N := by
  have hU := permOp_unitary (eW M N)
  rw [← opW_eq] at hU
  obtain ⟨hWW, hWW'⟩ := hU
  ext ψ
  rw [coupledSpace, Submodule.mem_map]
  constructor
  · intro hψ
    refine ⟨(opW M N)ᴴ *ᵥ ψ, ?_, ?_⟩
    · rw [mem_codeSpace] at hψ ⊢
      constructor
      · intro g hg
        have hmem : matE M N *ᵥ g ∈ (coupledCode S K M N).SX :=
          Submodule.mem_map_of_mem (f := (matE M N).mulVecLin) hg
        have h1 := hψ.1 _ hmem
        rw [← conj_pauliX] at h1
        calc pauliX g *ᵥ ((opW M N)ᴴ *ᵥ ψ)
            = ((opW M N)ᴴ * opW M N) *ᵥ (pauliX g *ᵥ ((opW M N)ᴴ *ᵥ ψ)) := by
              rw [hWW, Matrix.one_mulVec]
          _ = (opW M N)ᴴ *ᵥ ((opW M N * pauliX g * (opW M N)ᴴ) *ᵥ ψ) := by
              simp only [← Matrix.mulVec_mulVec]
          _ = (opW M N)ᴴ *ᵥ ψ := by rw [h1]
      · intro h hh
        have hmem : matEinvT M N *ᵥ h ∈ (coupledCode S K M N).SZ :=
          Submodule.mem_map_of_mem (f := (matEinvT M N).mulVecLin) hh
        have h1 := hψ.2 _ hmem
        rw [← conj_pauliZ] at h1
        calc pauliZ h *ᵥ ((opW M N)ᴴ *ᵥ ψ)
            = ((opW M N)ᴴ * opW M N) *ᵥ (pauliZ h *ᵥ ((opW M N)ᴴ *ᵥ ψ)) := by
              rw [hWW, Matrix.one_mulVec]
          _ = (opW M N)ᴴ *ᵥ ((opW M N * pauliZ h * (opW M N)ᴴ) *ᵥ ψ) := by
              simp only [← Matrix.mulVec_mulVec]
          _ = (opW M N)ᴴ *ᵥ ψ := by rw [h1]
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec]
  · rintro ⟨φ, hφ, rfl⟩
    rw [Matrix.mulVecLin_apply]
    rw [mem_codeSpace] at hφ ⊢
    constructor
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hg'
      rw [Matrix.mulVecLin_apply, ← conj_pauliX, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (opW M N * pauliX g), hWW, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hφ.1 g hg]
    · intro h' hh'
      obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hh'
      rw [Matrix.mulVecLin_apply, ← conj_pauliZ, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (opW M N * pauliZ h), hWW, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hφ.2 h hh]

lemma inrVec_dot' (y : BVec κ) (w : BVec (σ ⊕ κ)) :
    (inrVec y : BVec (σ ⊕ κ)) ⬝ᵥ w = y ⬝ᵥ (fun q => w (Sum.inr q)) := by
  simp [inrVec, joinVec, dotProduct, Fintype.sum_sum_type]

lemma allPlus_stab : (allPlus κ).IsStabilizerState := by
  show (⊤ : Submodule (ZMod 2) (BVec κ)) = perp ⊥
  ext v
  simp only [Submodule.mem_top, true_iff]
  rw [mem_perp]
  intro y hy
  rw [Submodule.mem_bot] at hy
  rw [hy, zero_dotProduct]

lemma plus_ind_eq :
    (open Classical in fun u => if u ∈ (allPlus κ).SX then (1 : ℂ) else 0) = plusState := by
  funext u
  simp [allPlus, plusState]

lemma plus_mem : (plusState : Vec κ) ∈ codeSpace (allPlus κ) := by
  rw [← plus_ind_eq]
  exact indK_mem (allPlus κ) allPlus_stab

lemma preserves_plus (S : CSSCode σ) (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ}
    (L : Fin n → Finset (σ ⊕ κ)) (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    ∀ ψ ∈ codeSpace (coupledCode S (allPlus κ) M N),
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈
        codeSpace (coupledCode S (allPlus κ) M N) := by
  rw [codeSpace_coupled]
  intro Φ hΦ
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hΦ
  rw [Matrix.mulVecLin_apply]
  have hdec := decomp S (allPlus κ) allPlus_stab hφ
  rw [plus_ind_eq] at hdec
  rw [hdec, hplus _ (seed_mem S (allPlus κ) hφ)]
  exact Submodule.mem_map_of_mem (tensor_mem S (allPlus κ) (hU _ (seed_mem S _ hφ)) plus_mem)

lemma R3 (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState)
    (hyp : ∀ y ∈ K.SZ, ∃ g ∈ (coupledCode S K M N).SX,
        Yp L (matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ))) = pauliX g) :
    ∀ ψ ∈ coupledSpace S K M N,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N := by
  have hK : K.IsValid := le_of_eq hK0
  have hQ : (coupledCode S K M N).IsValid := Q_valid S K hS hK M N
  have hQp : (coupledCode S (allPlus κ) M N).IsValid :=
    Q_valid S (allPlus κ) hS (le_of_eq allPlus_stab) M N
  have hpresP := preserves_plus S M N L U hU hplus
  rw [← codeSpace_coupled]
  apply GL2
  intro b hb
  obtain ⟨z, hz, y, hy, rfl⟩ := (mem_coupledSZ S K M N b).mp hb
  have hsplit : matEinvT M N *ᵥ joinVec z y =
      matEinvT M N *ᵥ joinVec z 0 + matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ)) := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext j; cases j <;> simp [joinVec, inrVec]
  have hbS : matEinvT M N *ᵥ joinVec z 0 ∈ (coupledCode S K M N).SZ :=
    (mem_coupledSZ S K M N _).mpr ⟨z, hz, 0, K.SZ.zero_mem, rfl⟩
  have hbK : matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ)) ∈ (coupledCode S K M N).SZ :=
    (mem_coupledSZ S K M N _).mpr ⟨0, S.SZ.zero_mem, y, hy, rfl⟩
  rw [hsplit]
  apply good_add L _ hQ hbK _ (hyp y hy)
  have hbSp : matEinvT M N *ᵥ joinVec z 0 ∈ (coupledCode S (allPlus κ) M N).SZ :=
    (mem_coupledSZ S (allPlus κ) M N _).mpr ⟨z, hz, 0, (allPlus κ).SZ.zero_mem, rfl⟩
  obtain ⟨hph, hcv⟩ := GL1 L _ hQp hpresP hbSp
  refine ⟨cvS L (matEinvT M N *ᵥ joinVec z 0), ?_, by rw [Yp_eq, hph, one_smul]⟩
  rw [memQSX_iff] at hcv ⊢
  have hcv' := (mem_prodSub _ _ _).mp hcv
  refine (mem_prodSub _ _ _).mpr ⟨hcv'.1, ?_⟩
  rw [hK0, mem_perp]
  intro y' hy'
  obtain ⟨gK, hgK, hYK⟩ := hyp y' hy'
  rw [Yp_eq] at hYK
  have hgK_eq := (pauliX_smul_inj hYK).1
  have h0 : (matEinvT M N *ᵥ joinVec z 0) ⬝ᵥ gK = 0 := (mem_perp _ _).mp (hQ hgK) _ hbS
  rw [← inrVec_dot', Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, cvS_symm, hgK_eq]
  exact h0

lemma tensorVec_apply (ψ' : Vec σ) (χ' : Vec κ) (x : BVec (σ ⊕ κ)) :
    tensorVec ψ' χ' x = ψ' (seedPart x) * χ' (kernelPart x) := rfl

lemma seedPart_add_inr (z : BVec (σ ⊕ κ)) (v : BVec κ) :
    seedPart (z + inrVec v) = seedPart z := by
  funext i; simp [seedPart, inrVec, joinVec]

lemma kernelPart_add_inr (z : BVec (σ ⊕ κ)) (v : BVec κ) :
    kernelPart (z + inrVec v) = kernelPart z + v := by
  funext q; simp [kernelPart, inrVec, joinVec]

lemma tensor_avg (ψ' : Vec σ) (χ' : Vec κ) :
    (∑ v : BVec κ, pauliX (inrVec v : BVec (σ ⊕ κ)) *ᵥ tensorVec ψ' χ') =
      (∑ w, χ' w) • tensorVec ψ' plusState := by
  funext z
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [pauliX_mulVec_apply, tensorVec_apply, seedPart_add_inr, kernelPart_add_inr,
    plusState, mul_one]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft (kernelPart z)) _ _ (fun v => rfl)

lemma zero_of_avg (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    {Δ : Vec (σ ⊕ κ)} (hΔ : Δ ∈ codeSpace (S.prod K))
    (hT : (∑ v : BVec κ, pauliX (inrVec v : BVec (σ ⊕ κ)) *ᵥ Δ) = 0) : Δ = 0 := by
  have hdec := decomp S K hK0 hΔ
  rw [hdec, tensor_avg] at hT
  have hne : (∑ w : BVec κ,
      (open Classical in fun u => if u ∈ K.SX then (1 : ℂ) else 0) w) ≠ 0 := by
    classical
    simp only [Finset.sum_boole]
    exact_mod_cast (Finset.card_pos.mpr ⟨0, by simp [K.SX.zero_mem]⟩).ne'
  have hδ : (fun s => Δ (joinVec s 0)) = 0 := by
    funext s
    have h1 := congrFun ((smul_eq_zero.mp hT).resolve_left hne) (joinVec s 0)
    simpa [tensorVec, plusState, joinVec] using h1
  rw [hdec, hδ]
  funext z
  simp [tensorVec]

lemma R4_core (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState) (W P : Op (σ ⊕ κ))
    (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (hcomm : ∀ a, pauliX a * (Wᴴ * P * W) = (Wᴴ * P * W) * pauliX a)
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      P *ᵥ (W *ᵥ tensorVec ψ plusState) = W *ᵥ tensorVec (U *ᵥ ψ) plusState)
    (hpres : ∀ ψ ∈ (codeSpace (S.prod K)).map W.mulVecLin,
      P *ᵥ ψ ∈ (codeSpace (S.prod K)).map W.mulVecLin)
    (ψ : Vec σ) (hψ : ψ ∈ codeSpace S) (χ : Vec κ) (hχ : χ ∈ codeSpace K) :
    P *ᵥ (W *ᵥ tensorVec ψ χ) = W *ᵥ tensorVec (U *ᵥ ψ) χ := by
  have hTcomm : ∀ φ : Vec (σ ⊕ κ),
      (∑ v : BVec κ, pauliX (inrVec v : BVec (σ ⊕ κ)) *ᵥ ((Wᴴ * P * W) *ᵥ φ)) =
        (Wᴴ * P * W) *ᵥ (∑ v : BVec κ, pauliX (inrVec v : BVec (σ ⊕ κ)) *ᵥ φ) := by
    intro φ
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
  have ht : tensorVec ψ χ ∈ codeSpace (S.prod K) := tensor_mem S K hψ hχ
  have hP't : (Wᴴ * P * W) *ᵥ tensorVec ψ χ ∈ codeSpace (S.prod K) := by
    obtain ⟨φ', hφ', hφ'eq⟩ := Submodule.mem_map.mp (hpres _ (Submodule.mem_map_of_mem ht))
    simp only [Matrix.mulVecLin_apply] at hφ'eq
    have e : (Wᴴ * P * W) *ᵥ tensorVec ψ χ = φ' := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hφ'eq, Matrix.mulVec_mulVec, hW1,
        Matrix.one_mulVec]
    rw [e]; exact hφ'
  have hUt : tensorVec (U *ᵥ ψ) χ ∈ codeSpace (S.prod K) := tensor_mem S K (hU ψ hψ) hχ
  have hΔmem := Submodule.sub_mem _ hP't hUt
  have hP'plus : (Wᴴ * P * W) *ᵥ tensorVec ψ plusState = tensorVec (U *ᵥ ψ) plusState := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hplus ψ hψ, Matrix.mulVec_mulVec, hW1,
      Matrix.one_mulVec]
  have hTΔ : (∑ v : BVec κ, pauliX (inrVec v : BVec (σ ⊕ κ)) *ᵥ
      ((Wᴴ * P * W) *ᵥ tensorVec ψ χ - tensorVec (U *ᵥ ψ) χ)) = 0 := by
    simp only [Matrix.mulVec_sub, Finset.sum_sub_distrib]
    rw [hTcomm, tensor_avg, tensor_avg, Matrix.mulVec_smul, hP'plus, sub_self]
  have hΔ0 := zero_of_avg S K hK0 hΔmem hTΔ
  rw [sub_eq_zero] at hΔ0
  have e2 : P *ᵥ (W *ᵥ tensorVec ψ χ) = W *ᵥ ((Wᴴ * P * W) *ᵥ tensorVec ψ χ) := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
  rw [e2, hΔ0]

lemma R4 (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState)
    (hpres : ∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) :
    ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ := by
  obtain ⟨hW1, hW2⟩ := permOp_unitary (eW M N)
  rw [← opW_eq] at hW1 hW2
  have hWW : ∀ X : Op (σ ⊕ κ), opW M N * ((opW M N)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW2, Matrix.one_mul]
  have hcommP : ∀ a, pauliX a * ((opW M N)ᴴ * (List.ofFn fun j => sqrtXParity (L j)).prod *
      opW M N) = ((opW M N)ᴴ * (List.ofFn fun j => sqrtXParity (L j)).prod * opW M N) *
        pauliX a := by
    intro a
    have hXa : pauliX a = (opW M N)ᴴ * pauliX (matE M N *ᵥ a) * opW M N := by
      rw [← conj_pauliX]
      simp only [← Matrix.mul_assoc]
      rw [hW1, Matrix.one_mul, Matrix.mul_assoc, hW1, Matrix.mul_one]
    have hPX := (pauliX_comm_prod L (matE M N *ᵥ a)).eq
    rw [hXa]
    simp only [Matrix.mul_assoc, hWW]
    rw [← Matrix.mul_assoc (pauliX (matE M N *ᵥ a)), hPX, Matrix.mul_assoc]
  intro ψ hψ χ hχ
  exact R4_core S K hK0 (opW M N) _ hW1 hW2 hcommP U hU hplus hpres ψ hψ χ hχ

end Coupled

end P2M_2f738100

open P2M_2f738100 in
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    (∀ b : BVec (σ ⊕ κ),
      (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b *
          ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ =
        pauliZ b * (((List.finRange n).filter fun j => b ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod) ∧
    ((∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ↔
      ∀ b ∈ (coupledCode S K M N).SZ, ∃ g ∈ (coupledCode S K M N).SX,
        (((List.finRange n).filter fun j => b ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod = pauliX g) ∧
    ((∀ y ∈ K.SZ, ∃ g ∈ (coupledCode S K M N).SX,
        (((List.finRange n).filter fun j => matEinvT M N *ᵥ inrVec y ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod = pauliX g) →
      ∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ∧
    ((∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) →
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ) := by
  have hK : K.IsValid := le_of_eq hK0
  have hQ : (coupledCode S K M N).IsValid := Q_valid S K hS hK M N
  refine ⟨fun b => R1 L b, ?_, R3 S K hS hK0 M N L U hU hplus, R4 S K hK0 M N L U hU hplus⟩
  rw [← codeSpace_coupled]
  exact ⟨fun h b hb => GL1' L _ hQ h hb, GL2 L _⟩
