-- Prove2me | solution 1 for NestedCollisionTS.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:47:19.283003+00:00
-- url     : https://prove2.me/submissions/32030d27-f39a-4f41-a1ce-fa445dec33bf

import Mathlib
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS
open scoped ComplexOrder

namespace N84

open Matrix

section unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma permMat_mem (σ : ι ≃ ι) : permMat σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  have h : ∀ x : ι, (if i = σ x then (1 : ℂ) else 0) * star (if j = σ x then (1 : ℂ) else 0) =
      if x = σ.symm i then (if j = i then 1 else 0) else 0 := by
    intro x
    by_cases hx : x = σ.symm i
    · subst hx; simp
    · have : i ≠ σ x := by
        intro h; apply hx; rw [h, Equiv.symm_apply_apply]
      simp [this, hx]
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_ite_eq']
  simp [eq_comm]

lemma diagonal_mem (f : ι → ℂ) (hf : ∀ i, f i * star (f i) = 1) :
    diagonal f ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have : (fun i => f i * (star f) i) = fun _ => (1 : ℂ) := by
    funext i; exact hf i
  rw [this, Matrix.diagonal_one]

lemma kron_one_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) (hU : U ∈ unitaryGroup α ℂ) :
    (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) ∈
      unitaryGroup (α × β) ℂ := by
  have heq : (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) =
      Matrix.kroneckerMap (· * ·) U (1 : Matrix β β ℂ) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [heq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_kronecker_one]

lemma submatrix_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (K : Matrix α α ℂ) (hK : K ∈ unitaryGroup α ℂ) (e : β ≃ α) :
    K.submatrix e e ∈ unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK
  rw [hK, Matrix.submatrix_one_equiv]

end unitary

section steps
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ}

lemma sgn_mul_star {k : ℕ} (a b : Fin (2 ^ k)) : sgn a b * star (sgn a b) = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  simp

lemma matStd_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (s : AStep Wk M l n) :
    s.matStd ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  cases s with
  | unitary U hU => exact kron_one_mem U hU
  | qH p =>
    apply diagonal_mem
    intro i
    split
    · exact sgn_mul_star _ _
    · simp
  | out p => exact permMat_mem _

lemma foldl_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (L : List (AStep Wk M l n))
    (acc : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (hacc : acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ) :
    L.foldl (fun acc s => s.matStd * acc) acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons s L ih =>
    simp only [List.foldl_cons]
    exact ih _ (Submonoid.mul_mem _ (matStd_mem s) hacc)

lemma op_mem (A' : AdvAlg Q M l n) :
    A'.op ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  foldl_mem _ 1 (Submonoid.one_mem _)

lemma storeMat_mem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (storeMat : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ :=
  permMat_mem _

lemma genMat_real [NeZero M] (hm : (Fintype.card (Tup M l) : ℝ) ≠ 1) :
    ∀ x z : Tup M l,
      ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) -
          ((if x = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) *
        ((if z = y then 1 else 0 : ℝ) -
          ((if z = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) = if x = z then 1 else 0 := by
  set m : ℝ := (Fintype.card (Tup M l) : ℝ) with hm_def
  set s : ℝ := (Real.sqrt m)⁻¹ with hs_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    have : 0 < Fintype.card (Tup M l) := Fintype.card_pos
    exact_mod_cast this
  have hm2 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hm)
  have hsqrt : 1 < Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hm2
  have hs_lt : s < 1 := by rw [hs_def]; exact inv_lt_one_of_one_lt₀ hsqrt
  have hs1 : 1 - s ≠ 0 := by linarith
  have hss : s ^ 2 * m = 1 := by
    rw [hs_def, inv_pow, Real.sq_sqrt (by linarith)]; field_simp
  set v : Tup M l → ℝ := fun y => (if y = tup0 then 1 else 0) - s with hv_def
  have hS2 : ∑ y, v y ^ 2 = 2 * (1 - s) := by
    have h1 : ∀ y, v y ^ 2 = (if y = tup0 then (1 - s) ^ 2 - s ^ 2 else 0) + s ^ 2 := by
      intro y; by_cases hy : y = tup0 <;> simp [hv_def, hy]
    rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm_def]
    nlinarith [hss]
  intro x z
  have e : ∀ y, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) =
      (if x = y then 1 else 0 : ℝ) * (if z = y then 1 else 0 : ℝ) -
        (if x = y then 1 else 0 : ℝ) * (v z * v y / (1 - s)) -
        (if z = y then 1 else 0 : ℝ) * (v x * v y / (1 - s)) +
        v x * v z / (1 - s) ^ 2 * v y ^ 2 := by
    intro y; field_simp; ring
  show ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) = if x = z then 1 else 0
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hS2]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hxz : x = z
  · subst hxz; simp only [if_true]; field_simp; ring
  · simp only [hxz, if_false, Ne.symm hxz]; field_simp; ring

lemma genMat_mem [NeZero M] :
    (genMat : Matrix (Tup M l) (Tup M l) ℂ) ∈ unitaryGroup (Tup M l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  by_cases hm : (Fintype.card (Tup M l) : ℝ) = 1
  · have : (genMat : Matrix (Tup M l) (Tup M l) ℂ) = 1 := by
      ext x y
      simp only [genMat, Matrix.of_apply, hm, if_true, Matrix.one_apply]
    rw [this, star_one, Matrix.mul_one]
  · ext x z
    simp only [Matrix.mul_apply, Matrix.star_apply, genMat, Matrix.of_apply, hm, if_false,
      Matrix.one_apply]
    have key := genMat_real hm x z
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, key]
    split_ifs <;> simp

/-- The reordering of the full system putting the challenge register `S` first. -/
def eS {Wk Dr : Type} :
    Sys8 Wk Dr M l ≃ Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1)))) where
  toFun i := (i.2.2.2.1, (i.1, (i.2.1, (i.2.2.1, i.2.2.2.2))))
  invFun a := (a.2.1, (a.2.2.1, (a.2.2.2.1, (a.1, a.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

lemma genSys_mem [NeZero M] {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr]
    [DecidableEq Dr] :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ := by
  have heq : (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      (Matrix.of fun (a b : Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1))))) =>
        if a.2 = b.2 then (genMat : Matrix (Tup M l) (Tup M l) ℂ) a.1 b.1 else 0).submatrix
        eS eS := by
    ext i j
    simp only [genSys, Matrix.submatrix_apply, Matrix.of_apply, eS, Equiv.coe_fn_mk,
      Prod.mk.injEq]
  rw [heq]
  exact submatrix_mem _ (kron_one_mem _ genMat_mem) _

end steps

section proj
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma diag01_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0) * (diagonal fun i => if p i then (1 : ℂ) else 0) =
      diagonal fun i => if p i then (1 : ℂ) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

lemma diag01_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp

lemma piReset_eq {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      diagonal fun i => if i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then (1 : ℂ) else 0 := by
  unfold piReset
  congr
  exact Subsingleton.elim _ _

lemma piReset_idem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) * piReset = piReset := by
  rw [piReset_eq, diag01_idem]

lemma piReset_herm {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ).IsHermitian := by
  rw [piReset_eq]; exact diag01_herm _

lemma piStep5_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) =
      diagonal fun i => if i.2.2.2.2.val = 1 ∧ IsValid i.2.2.2.1 ∧
        tupleSum i.2.2.1 i.2.2.2.1 = yH i.2.2.1 then (1 : ℂ) else 0 := by
  unfold piStep5
  congr
  exact Subsingleton.elim _ _

lemma piStep5_idem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * piStep5 yH =
      piStep5 yH := by
  rw [piStep5_eq, diag01_idem]

lemma piStep5_herm {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ).IsHermitian := by
  rw [piStep5_eq]; exact diag01_herm _

/-- The unitary `V` with `Π_FlipTest = V† Π₅ V`. -/
noncomputable def Vmat (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  (storeMat)ᴴ * A'.op * storeMat * genSys

lemma Vmat_mem (A' : AdvAlg Q M l n) :
    Vmat A' ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ := by
  unfold Vmat
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (op_mem A'))
    storeMat_mem) genSys_mem
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem storeMat_mem

lemma piFT_eq (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH = star (Vmat A') * piStep5 yH * Vmat A' := by
  unfold piFT Vmat
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma piFT_idem (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH * piFT A' yH = piFT A' yH := by
  have hV := Vmat_mem A'
  rw [Matrix.mem_unitaryGroup_iff] at hV
  rw [piFT_eq]
  calc star (Vmat A') * piStep5 yH * Vmat A' * (star (Vmat A') * piStep5 yH * Vmat A')
      = star (Vmat A') * piStep5 yH * (Vmat A' * star (Vmat A')) * piStep5 yH * Vmat A' := by
        simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * (piStep5 yH * piStep5 yH) * Vmat A' := by
        rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * piStep5 yH * Vmat A' := by rw [piStep5_idem]

lemma piFT_herm (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    (piFT A' yH).IsHermitian := by
  rw [piFT_eq, Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (piStep5_herm yH).eq,
    Matrix.mul_assoc]

end proj

section algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma powAB (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (A * B) ^ (j + 1) = (A * B * A) ^ j * (A * B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (A * B) ^ (j + 1 + 1) = (A * B) ^ (j + 1) * (A * B) := pow_succ _ _
      _ = (A * B * A) ^ j * (A * B) * (A * B) := by rw [ih]
      _ = (A * B * A) ^ j * (A * B * A) * (A * B) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A B, hA]
      _ = (A * B * A) ^ (j + 1) * (A * B) := by rw [pow_succ]

lemma powBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (B * A) ^ (j + 1) = (B * A) * (A * B * A) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hBA : (B * A) * (A * B * A) = (B * A) * (B * A) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A, hA]
    calc (B * A) ^ (j + 1 + 1) = (B * A) * (B * A) ^ (j + 1) := pow_succ' _ _
      _ = (B * A) * ((B * A) * (A * B * A) ^ j) := by rw [ih]
      _ = ((B * A) * (B * A)) * (A * B * A) ^ j := by simp only [Matrix.mul_assoc]
      _ = ((B * A) * (A * B * A)) * (A * B * A) ^ j := by rw [hBA]
      _ = (B * A) * (A * B * A) ^ (j + 1) := by rw [pow_succ' (A * B * A) j, Matrix.mul_assoc]

lemma powABBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (hB : B * B = B) (j : ℕ) :
    (A * B) ^ (j + 1) * (B * A) ^ (j + 1) = (A * B * A) ^ (2 * j + 1) := by
  rw [powAB A B hA, powBA A B hA]
  have hmid : (A * B) * (B * A) = A * B * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B A, hB, Matrix.mul_assoc]
  calc (A * B * A) ^ j * (A * B) * ((B * A) * (A * B * A) ^ j)
      = (A * B * A) ^ j * ((A * B) * (B * A)) * (A * B * A) ^ j := by
        simp only [Matrix.mul_assoc]
    _ = (A * B * A) ^ j * (A * B * A) * (A * B * A) ^ j := by rw [hmid]
    _ = (A * B * A) ^ (2 * j + 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; ring

lemma trace_spectral (ρ M : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    ∃ (w μ : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ μ i) ∧
      ∀ p : ℕ, (ρ * M ^ p).trace.re = ∑ i, w i * μ i ^ p := by
  have hMH := hM.1
  set U : Matrix ι ι ℂ := (hMH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hspec := hMH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set μ := hMH.eigenvalues with hμ_def
  have hμ : ∀ i, 0 ≤ μ i := hM.eigenvalues_nonneg
  have hpow : ∀ p : ℕ, M ^ p = U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U := by
    intro p
    induction p with
    | zero => simp [hUU']
    | succ p ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hspec]
      calc U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U *
            (U * diagonal (RCLike.ofReal ∘ hMH.eigenvalues) * star U)
          = U * (diagonal (fun i => ((μ i : ℂ)) ^ p) * (star U * U) *
              diagonal (RCLike.ofReal ∘ hMH.eigenvalues)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => ((μ i : ℂ)) ^ (p + 1)) * star U := by
            rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2
  set X : Matrix ι ι ℂ := star U * ρ * U with hX
  have hXpsd : X.PosSemidef := by
    rw [hX, Matrix.star_eq_conjTranspose]
    exact hρ.conjTranspose_mul_mul_same U
  refine ⟨fun i => (X i i).re, μ, fun i => ?_, hμ, fun p => ?_⟩
  · have := hXpsd.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  · rw [hpow p]
    have htr : (ρ * (U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U)).trace =
        (X * diagonal (fun i => ((μ i : ℂ)) ^ p)).trace := by
      rw [hX, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

lemma cs_pow (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (j : ℕ) :
    (∑ i, w i * μ i ^ (2 * j + 3)) ^ 2 ≤
      (∑ i, w i * μ i ^ (2 * j + 1)) * (∑ i, w i * μ i ^ (2 * j + 5)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i))
    (fun i => Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
  have e1 : ∀ i, Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
      (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) = w i * μ i ^ (2 * j + 3) := by
    intro i
    have h1 := Real.mul_self_sqrt (hw i)
    have h2 := Real.mul_self_sqrt (hμ i)
    calc Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
          (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (Real.sqrt (μ i) * Real.sqrt (μ i)) *
            μ i ^ (2 * j + 2) := by ring
      _ = w i * μ i ^ (2 * j + 3) := by rw [h1, h2]; ring
  have e2 : ∀ i, (Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i)) ^ 2 = w i * μ i ^ (2 * j + 1) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  have e3 : ∀ i, (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) ^ 2 =
      w i * μ i ^ (2 * j + 5) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  simp only [e1, e2, e3] at hcs
  exact hcs

lemma ratio_of_logconvex (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) : b / a ≤ c / b := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · rw [← hb0, zero_div, div_zero]
  · have hapos : 0 < a := by
      rcases eq_or_lt_of_le ha with ha0 | hapos
      · rw [← ha0, zero_mul] at h; nlinarith
      · exact hapos
    rw [div_le_div_iff₀ hapos hbpos]
    nlinarith

end algebra

section rho
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma rhoStd_psd (A' : AdvAlg Q M l n) : (rhoStd A').PosSemidef := by
  classical
  let good : Sys8 (Q × A'.A) (DStd M n) M l → Prop := fun i =>
    i.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
  let v : Q → Sys8 (Q × A'.A) (DStd M n) M l → ℂ := fun q i => if i.1.1 = q ∧ good i then 1 else 0
  set c : ℝ := ((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h : rhoStd A' = ∑ q, c • vecMulVec (v q) (star (v q)) := by
    ext i j
    simp only [rhoStd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply]
    by_cases hij : i.1.1 = j.1.1 ∧ good i ∧ good j
    · obtain ⟨h1, hi, hj⟩ := hij
      rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
      rw [Finset.sum_eq_single i.1.1]
      · have hv1 : v i.1.1 i = 1 := by simp [v, hi]
        have hv2 : v i.1.1 j = 1 := by simp [v, hj, h1]
        rw [hv1, hv2, star_one, mul_one, Complex.real_smul, mul_one, hc]
      · intro q _ hq
        simp [v, Ne.symm hq]
      · simp
    · rw [if_neg]
      · symm
        apply Finset.sum_eq_zero
        intro q _
        simp only [v]
        by_cases hq1 : i.1.1 = q ∧ good i
        · by_cases hq2 : j.1.1 = q ∧ good j
          · exfalso; exact hij ⟨hq1.1.trans hq2.1.symm, hq1.2, hq2.2⟩
          · simp [hq2]
        · simp [hq1]
      · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4⟩
        exact hij ⟨h1, ⟨hi1, hi2, hi3, hi4⟩, ⟨hj1, hj2, hj3, hj4⟩⟩
  rw [h]
  apply Matrix.posSemidef_sum
  intro q _
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc0

end rho

end N84

open N84 Matrix

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k : ℕ) (hk : 2 ≤ k) :
    pUniform A' yH k / pUniform A' yH (k - 1) ≤
      pUniform A' yH (k + 1) / pUniform A' yH k := by
  set B := piFT A' yH with hB
  set A := (piReset : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    with hA
  have hAA : A * A = A := piReset_idem
  have hBB : B * B = B := piFT_idem A' yH
  have hAH : A.IsHermitian := piReset_herm
  have hBH : B.IsHermitian := piFT_herm A' yH
  have hMpsd : (A * B * A).PosSemidef := by
    have : A * B * A = (B * A)ᴴ * (B * A) := by
      rw [Matrix.conjTranspose_mul, hAH.eq, hBH.eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B B A, hBB]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨w, μ, hw, hμ, htr⟩ := trace_spectral (rhoStd A') (A * B * A) (rhoStd_psd A') hMpsd
  have hP : ∀ j : ℕ, pUniform A' yH (j + 1) = ∑ i, w i * μ i ^ (2 * j + 1) := by
    intro j
    unfold pUniform
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, powABBA A B hAA hBB j]
    exact htr _
  have hnn : ∀ p : ℕ, 0 ≤ ∑ i, w i * μ i ^ p := fun p =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (hμ i) p))
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e1 : j + 2 - 1 = j + 1 := by omega
  rw [e1]
  have h1 := hP j
  have h2 := hP (j + 1)
  have h3 := hP (j + 2)
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at h2
  rw [show 2 * (j + 2) + 1 = 2 * j + 5 by ring] at h3
  rw [show j + 2 + 1 = j + 2 + 1 from rfl] at h3
  rw [show j + 2 = j + 1 + 1 by ring, h2, h1, show j + 1 + 1 + 1 = j + 2 + 1 by ring, h3]
  exact ratio_of_logconvex _ _ _ (hnn _) (hnn _) (hnn _) (cs_pow w μ hw hμ j)
