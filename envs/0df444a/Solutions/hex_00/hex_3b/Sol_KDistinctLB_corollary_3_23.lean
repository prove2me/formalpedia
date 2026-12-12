-- Prove2me | solution 1 for KDistinctLB.corollary_3_23
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:01:16.291167+00:00
-- url     : https://prove2.me/submissions/a07274ce-d68c-41b0-b78a-226fdb4cb966

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge

open Classical
open scoped Kronecker

namespace KDistinctLB

-- Specify the product instance explicitly for rectangular matrices.
private abbrev matrixComp {ι κ τ : Type*} [Fintype κ]
    (B : Matrix τ κ ℂ) (C : Matrix κ ι ℂ) : Matrix τ ι ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid B C

private theorem zeta_eq_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    zeta q a = ZMod.stdAddChar a := by
  have h := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
  simpa [SelectiveDPT.rootPow, ZMod.natCast_zmod_val] using h.symm

private theorem zeta_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    zeta q (a + b) = zeta q a * zeta q b := by
  simpa only [zeta_eq_stdAddChar] using (ZMod.stdAddChar (N := q)).map_add_eq_mul a b

private theorem star_zeta_mul_self {q : ℕ} [NeZero q] (a : ZMod q) :
    star (zeta q a) * zeta q a = 1 := by
  rw [zeta_eq_stdAddChar, ZMod.stdAddChar_apply]
  change (starRingEnd ℂ) (ZMod.toCircle a : ℂ) * (ZMod.toCircle a : ℂ) = 1
  rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]

private theorem fourier_shift {n q : ℕ} [NeZero q]
    (i : Fin n) (c : ZMod q) (σ x : Inp n q) :
    fourier (σ + Pi.single i c) x = zeta q (c * x i) * fourier σ x := by
  let δ : Inp n q := Pi.single i c
  have h : (∑ j, (σ + δ) j * x j) = (∑ j, σ j * x j) + c * x i := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [δ]
    · intro j _ hj
      simp [δ, hj]
    · simp
  change fourier (σ + δ) x = _
  simp only [fourier, PiLp.toLp_apply, h, zeta_add]
  ring

private theorem insert_supp_shift {n q : ℕ} [NeZero q]
    (i : Fin n) (c : ZMod q) (σ : Inp n q) :
    insert i (supp (σ + Pi.single i c)) = insert i (supp σ) := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, supp]

/-- After adjoining the query index, the Fourier support condition is invariant under
translation of the frequency at that index. -/
private theorem augmented_proj_phase {n q : ℕ} [NeZero q]
    (L : Set (Finset (Fin n))) (i : Fin n) (c : ZMod q) (x y : Inp n q) :
    fourierProj {S | insert i S ∈ L} x y * zeta q (c * y i) =
      zeta q (c * x i) * fourierProj {S | insert i S ∈ L} x y := by
  classical
  let f (σ : Inp n q) := if insert i (supp σ) ∈ L then
    fourier σ x * star (fourier σ y) else 0
  change (∑ σ, f σ) * zeta q (c * y i) = zeta q (c * x i) * ∑ σ, f σ
  let δ : Inp n q := Pi.single i c
  have hreindex : (∑ σ, f (σ + δ)) = ∑ σ, f σ :=
    Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)
  conv_lhs => rw [← hreindex]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only [f, δ]
  rw [insert_supp_shift]
  split_ifs
  · rw [fourier_shift, fourier_shift, star_mul]
    calc
      _ = (zeta q (c * x i) * (fourier σ x * star (fourier σ y))) *
          (star (zeta q (c * y i)) * zeta q (c * y i)) := by ring
      _ = _ := by rw [star_zeta_mul_self, mul_one]
  · rw [zero_mul, mul_zero]

private theorem fourierProj_add_boundary {n q : ℕ} [NeZero q] {M : Type*}
    (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L)
    (μ : M) (i : Fin n) (x y : Inp n q) :
    fourierProj (L μ) x y + fourierProj (Ldel L i μ) x y =
      fourierProj {S | insert i S ∈ L μ} x y := by
  classical
  unfold fourierProj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : supp σ ∈ L μ
  · have hins : insert i (supp σ) ∈ L μ :=
      (hL μ).2 _ _ (Finset.subset_insert _ _) hs
    simp [Ldel, hs, hins]
  · simp [Ldel, hs]

private theorem knowOp_entry {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (j : I) (y : Inp n q) :
    P.knowOp L j y =
      ((Real.sqrt (P.typeProb (P.typ j)) : ℝ) : ℂ) *
        (P.UpsT (P.typ j) j (P.str j) * fourierProj (L (P.typ j)) (P.str j) y) := by
  classical
  have entry (μ : M) : P.knowOpT L μ j y =
      P.UpsT μ j (P.str j) * fourierProj (L μ) (P.str j) y := by
    change (∑ x, P.UpsT μ j x * fourierProj (L μ) x y) = _
    rw [Finset.sum_eq_single (P.str j)]
    · intro x _ hx
      simp [HiddenProblem.UpsT, Ne.symm hx]
    · simp
  simp only [HiddenProblem.knowOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entry]
  rw [Finset.sum_eq_single (P.typ j)]
  · intro μ _ hμ
    simp [HiddenProblem.UpsT, Ne.symm hμ]
  · simp

private theorem query_commutes_with_augmented {n q : ℕ} [NeZero q] {M I R W : Type*}
    [Fintype M] [Fintype I] [Fintype W] [DecidableEq W]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) :
    matrixComp (liftA (P.knowOp L) + P.psiDel (W := W) L) combOracleX =
      matrixComp P.combOracleY (liftA (P.knowOp L) + P.psiDel (W := W) L) := by
  classical
  apply Matrix.ext
  intro ⟨j, a⟩ ⟨y, b⟩
  simp only [matrixComp, combOracleX, HiddenProblem.combOracleY, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, liftA, Matrix.kronecker_apply, Matrix.one_apply, HiddenProblem.psiDel]
  by_cases hab : a = b
  · subst b
    simp only [if_true, mul_one, knowOp_entry, ← mul_add, fourierProj_add_boundary L hL]
    simp only [mul_assoc, augmented_proj_phase]
    ring
  · simp [hab]

private theorem app_comp {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix τ κ ℂ) (C : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (matrixComp B C) v = app B (app C v) := by
  simp [matrixComp, app, Matrix.mulVec_mulVec]

private theorem app_add_matrix {ι κ : Type*} [Fintype ι]
    (B C : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (B + C) v = app B v + app C v := by
  simp [app, Matrix.add_mulVec]

private theorem app_add_vector {ι κ : Type*} [Fintype ι]
    (B : Matrix κ ι ℂ) (v w : EuclideanSpace ℂ ι) :
    app B (v + w) = app B v + app B w := by
  simp [app, Matrix.mulVec_add]

private theorem app_norm_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : B ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖app B v‖ = ‖v‖ := by
  let f := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hf : f B ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    Unitary.map_mem f hB
  exact ContinuousLinearMap.norm_map_of_mem_unitary hf v

private theorem onA_unitary {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (U : Matrix.unitaryGroup α ℂ) :
    onA (ι := ι) (U : Matrix α α ℂ) ∈ Matrix.unitaryGroup (ι × α) ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, onA,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, hU, Matrix.one_kronecker_one]

private theorem combOracleY_unitary {n q : ℕ} [NeZero q] {M I R W : Type*}
    [Fintype I] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R) :
    P.combOracleY (W := W) ∈ Matrix.unitaryGroup (I × Reg n q W) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, HiddenProblem.combOracleY,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Pi.star_apply, star_zeta_mul_self, Matrix.diagonal_one]

private theorem liftA_mul_onA {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    (K : Matrix κ ι ℂ) (U : Matrix α α ℂ) :
    matrixComp (liftA K) (onA U) = matrixComp (onA U) (liftA K) := by
  unfold liftA onA
  simp only [matrixComp, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_one,
    Matrix.one_mul]

end KDistinctLB

open KDistinctLB

theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) (A : QueryAlg n q W R) (t : ℕ) :
    ‖app (liftA (P.knowOp L)) (A.psi (t + 1))‖ - ‖app (liftA (P.knowOp L)) (A.psi t)‖ ≤
      ‖app (P.psiDel (W := W) L) (A.psi' t)‖ + ‖app (P.psiDel (W := W) L) (A.psi (t + 1))‖ := by
  classical
  let K : Matrix (I × Reg n q W) (Inp n q × Reg n q W) ℂ := liftA (P.knowOp L)
  let D := P.psiDel (W := W) L
  let O := P.combOracleY (W := W)
  have hO (v : EuclideanSpace ℂ (I × Reg n q W)) : ‖app O v‖ = ‖v‖ :=
    app_norm_of_unitary O (combOracleY_unitary P) v
  have hbefore : ‖app K (A.psi' t)‖ = ‖app K (A.psi t)‖ := by
    unfold QueryAlg.psi'
    change ‖app (liftA (P.knowOp L)) (app (onA (A.U t : Matrix _ _ ℂ)) (A.psi t))‖ = _
    rw [← app_comp, liftA_mul_onA, app_comp]
    exact app_norm_of_unitary _ (onA_unitary (A.U t)) _
  have hafter : app combOracleX (A.psi' t) = A.psi (t + 1) := rfl
  have hcomm : matrixComp (K + D) combOracleX = matrixComp O (K + D) :=
    query_commutes_with_augmented P L hL
  let x := app K (A.psi (t + 1))
  let y := app O (app K (A.psi' t))
  let u := app O (app D (A.psi' t))
  let v := app D (A.psi (t + 1))
  have hsum : x + v = y + u := by
    have h := congrArg (fun B => app B (A.psi' t)) hcomm
    simpa only [app_comp, hafter, app_add_matrix, app_add_vector] using h
  have hdiff : x - y = u - v := by
    calc
      x - y = (x + v) - (y + u) + (u - v) := by abel
      _ = u - v := by rw [hsum, sub_self, zero_add]
  change ‖x‖ - ‖app K (A.psi t)‖ ≤ ‖app D (A.psi' t)‖ + ‖v‖
  calc
    ‖x‖ - ‖app K (A.psi t)‖ = ‖x‖ - ‖y‖ := by rw [show ‖y‖ = _ from (hO _).trans hbefore]
    _ ≤ ‖x - y‖ := norm_sub_norm_le _ _
    _ = ‖u - v‖ := congrArg norm hdiff
    _ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    _ = ‖app D (A.psi' t)‖ + ‖v‖ := by rw [show ‖u‖ = _ from hO _]
