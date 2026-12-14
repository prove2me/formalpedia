-- Prove2me | solution 1 for PathCount2k.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:21:51.354799+00:00
-- url     : https://prove2.me/submissions/03ba6cd8-b2df-4f93-a62e-d1e8e3845433

import Mathlib
import Definitions.hex_31.hex_01.Def_PathCount2k_Graph
import Definitions.hex_90.hex_9a.Def_PathCount2k_Exterior
import Definitions.hex_c4.hex_1f.Def_PathCount2k_Gaussian

open MeasureTheory ProbabilityTheory

open PathCount2k

namespace P2M_407f108f

set_option linter.unusedSimpArgs false

open Matrix

lemma gauss_mgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = fun t ↦ Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]
  ext t
  simp

lemma hd (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t ↦ p t * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
  ext t
  have h1 : HasDerivAt (fun t ↦ Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    ring
  exact ((hp t).mul h1).deriv.trans (by ring)

lemma gauss_moment_eq_iteratedDeriv (n : ℕ) :
    ∫ x, x ^ n ∂(gaussianReal 0 1) = iteratedDeriv n (fun t ↦ Real.exp (t ^ 2 / 2)) 0 := by
  rw [← gauss_mgf, iteratedDeriv_mgf_zero (by simp)]
  rfl

lemma i0 : iteratedDeriv 0 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (1 : ℝ) * Real.exp (t ^ 2 / 2) := by
  simp

lemma i1 : iteratedDeriv 1 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ t * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i0, hd (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ hasDerivAt_const t 1)]
  ext t; ring

lemma i2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i1, hd (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ hasDerivAt_id' t)]
  ext t; ring

lemma i3 : iteratedDeriv 3 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i2, hd (fun t ↦ 1 + t ^ 2) (fun t ↦ 2 * t)]
  · ext t; ring
  · intro t
    exact ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)

lemma i4 : iteratedDeriv 4 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
    fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  rw [iteratedDeriv_succ, i3, hd (fun t ↦ 3 * t + t ^ 3) (fun t ↦ 3 + 3 * t ^ 2)]
  · ext t; ring
  · intro t
    have h := ((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)
    have e : (fun t : ℝ => 3 * t + t ^ 3) = (fun y => 3 * y) + fun x => x ^ 3 := rfl
    rw [e]
    exact h.congr_deriv (by norm_num)

/-- Gaussian moments `E[X^n]` for `n ≤ 4`. -/
noncomputable def gm (n : ℕ) : ℝ := ∫ x, x ^ n ∂(gaussianReal 0 1)

lemma gm0 : gm 0 = 1 := by
  unfold gm; rw [gauss_moment_eq_iteratedDeriv, i0]; norm_num
lemma gm1 : gm 1 = 0 := by
  unfold gm; rw [gauss_moment_eq_iteratedDeriv, i1]; norm_num
lemma gm2 : gm 2 = 1 := by
  unfold gm; rw [gauss_moment_eq_iteratedDeriv, i2]; norm_num
lemma gm3 : gm 3 = 0 := by
  unfold gm; rw [gauss_moment_eq_iteratedDeriv, i3]; norm_num
lemma gm4 : gm 4 = 3 := by
  unfold gm; rw [gauss_moment_eq_iteratedDeriv, i4]; norm_num

lemma integrable_gauss_pow (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp) n

/-- the exponent vector of the monomial `a i * a j * a l * a p` -/
def cnt {k : ℕ} (i j l p : Fin k) (x : Fin k) : ℕ :=
  (if i = x then 1 else 0) + (if j = x then 1 else 0) + (if l = x then 1 else 0) +
    (if p = x then 1 else 0)

lemma mono_eq {k : ℕ} (i j l p : Fin k) (a : Fin k → ℝ) :
    a i * a j * a l * a p = ∏ x, a x ^ cnt i j l p x := by
  simp only [cnt, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole, Finset.mem_univ,
    if_true]

lemma mono_integrable {k : ℕ} (i j l p : Fin k) :
    Integrable (fun a : Fin k → ℝ => a i * a j * a l * a p)
      (Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  simp_rw [mono_eq i j l p]
  exact Integrable.fintype_prod (f := fun x (y : ℝ) => y ^ cnt i j l p x)
    (fun x => integrable_gauss_pow _)

lemma prod_single {k : ℕ} (f : Fin k → ℝ) (i : Fin k) (h : ∀ x, x ≠ i → f x = 1) :
    ∏ x, f x = f i :=
  Finset.prod_eq_single i (fun x _ hx => h x hx) (by simp)

lemma prod_pair {k : ℕ} (f : Fin k → ℝ) (i l : Fin k) (hil : i ≠ l)
    (h : ∀ x, x ≠ i → x ≠ l → f x = 1) : ∏ x, f x = f i * f l := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, l}) (fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2)]
  exact Finset.prod_pair hil

lemma prod_zero {k : ℕ} (f : Fin k → ℝ) (i : Fin k) (h : f i = 0) : ∏ x, f x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) h

lemma moment4 {k : ℕ} (i j l p : Fin k) :
    ∫ a, a i * a j * a l * a p ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) =
      (if i = j then 1 else 0) * (if l = p then 1 else 0) +
        (if i = l then 1 else 0) * (if j = p then 1 else 0) +
          (if i = p then 1 else 0) * (if j = l then 1 else 0) := by
  simp_rw [mono_eq i j l p]
  rw [integral_fintype_prod_eq_prod (f := fun x (y : ℝ) => y ^ cnt i j l p x)]
  change ∏ x, gm (cnt i j l p x) = _
  by_cases hij : i = j
  · subst hij
    by_cases hlp : l = p
    · subst hlp
      by_cases hil : i = l
      · subst hil
        rw [prod_single _ i (fun x hx => by simp [cnt, Ne.symm hx, gm0])]
        simp [cnt, gm4]; norm_num
      · rw [prod_pair _ i l hil (fun x hx hx' => by simp [cnt, Ne.symm hx, Ne.symm hx', gm0])]
        simp [cnt, hil, Ne.symm hil, gm2]
    · by_cases hil : i = l
      · subst hil
        rw [prod_zero _ p (by simp [cnt, hlp, gm1])]
        simp [hlp]
      · rw [prod_zero _ l (by simp [cnt, hil, hlp, Ne.symm hlp, gm1])]
        simp [hil, hlp]
  · by_cases hil : i = l
    · subst hil
      by_cases hjp : j = p
      · subst hjp
        rw [prod_pair _ i j hij (fun x hx hx' => by simp [cnt, Ne.symm hx, Ne.symm hx', gm0])]
        simp [cnt, hij, Ne.symm hij, gm2]
      · rw [prod_zero _ j (by simp [cnt, hij, hjp, Ne.symm hjp, gm1])]
        simp [hij, hjp, Ne.symm hij]
    · by_cases hip : i = p
      · subst hip
        by_cases hjl : j = l
        · subst hjl
          rw [prod_pair _ i j hij (fun x hx hx' => by simp [cnt, Ne.symm hx, Ne.symm hx', gm0])]
          simp [cnt, hij, Ne.symm hij, gm2]
        · rw [prod_zero _ j (by simp [cnt, hij, hjl, Ne.symm hjl, gm1])]
          simp [hij, hil, hjl]
      · rw [prod_zero _ i (by simp [cnt, Ne.symm hij, Ne.symm hil, Ne.symm hip, gm1])]
        simp [hij, hil, hip]


lemma quad_expand {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    (a ⬝ᵥ Q *ᵥ a) ^ 2 = ∑ i, ∑ j, ∑ l, ∑ p, (Q i j * Q l p) * (a i * a j * a l * a p) := by
  simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ => by ring))))

lemma delta_sum {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ p, (Q i j * Q l p) *
      ((if i = j then 1 else 0) * (if l = p then 1 else 0) +
        (if i = l then 1 else 0) * (if j = p then 1 else 0) +
          (if i = p then 1 else 0) * (if j = l then 1 else 0) : ℝ) =
      Q.trace ^ 2 + (Q * Qᵀ).trace + (Q * Q).trace := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq,
    Finset.sum_mul_sum]

lemma quad_moment {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    ∫ a, (a ⬝ᵥ Q *ᵥ a) ^ 2 ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) =
      Q.trace ^ 2 + (Q * Qᵀ).trace + (Q * Q).trace := by
  have hint : ∀ i j l p : Fin k, Integrable (fun a : Fin k → ℝ => (Q i j * Q l p) *
      (a i * a j * a l * a p)) (Measure.pi fun _ : Fin k => gaussianReal 0 1) :=
    fun i j l p => (mono_integrable i j l p).const_mul _
  simp_rw [quad_expand Q]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun l _ => integrable_finsetSum _ (fun p _ => hint i j l p))))]
  rw [← delta_sum Q]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun l _ => integrable_finsetSum _ (fun p _ => hint i j l p)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun p _ => hint i j l p))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_finsetSum _ (fun p _ => hint i j l p)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_const_mul, moment4]


lemma sign_aux (m i j : ℕ) : (-1 : ℝ) ^ (m + 1 + j) * (-1) ^ (i + m) = -((-1) ^ (i + j)) := by
  rw [← pow_add, show m + 1 + j + (i + m) = (i + j) + 2 * m + 1 by ring, pow_succ, pow_add,
    pow_mul]
  norm_num

lemma det_bordered {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    M.det = M (Fin.last m) (Fin.last m) * (M.submatrix Fin.castSucc Fin.castSucc).det -
      ∑ j : Fin m, ∑ i : Fin m, M (Fin.last m) (Fin.castSucc j) *
        (M.submatrix Fin.castSucc Fin.castSucc).adjugate j i * M (Fin.castSucc i) (Fin.last m) := by
  cases m with
  | zero =>
    simp [Matrix.det_unique]
  | succ m =>
    rw [det_succ_row M (Fin.last (m + 1)), Fin.sum_univ_castSucc]
    simp only [Fin.succAbove_last]
    have hlast : ((-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hlast, one_mul, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [det_succ_column _ (Fin.last m), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (Fin.castSucc j).succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      rfl
    have h2 : (M.submatrix Fin.castSucc (Fin.castSucc j).succAbove).submatrix i.succAbove
        (Fin.last m).succAbove =
        (M.submatrix Fin.castSucc Fin.castSucc).submatrix i.succAbove j.succAbove := by
      ext a b
      simp [Fin.succAbove_last]
    simp only [submatrix_apply, h1, h2, adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_last, Fin.val_castSucc]
    have := sign_aux m i j
    linear_combination (M (Fin.last (m + 1)) (Fin.castSucc j) * M (Fin.castSucc i) (Fin.last (m + 1)) *
      ((M.submatrix Fin.castSucc Fin.castSucc).submatrix i.succAbove j.succAbove).det) * this


/-- the matrix `V` with the extra last row `a` -/
def bord {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) : Matrix (Fin (m + 1)) (Fin k) ℝ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℝ) (a j) (fun i' => V i' j) i

noncomputable def Qm {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (V * Vᵀ).det • (1 : Matrix (Fin k) (Fin k) ℝ) - Vᵀ * (V * Vᵀ).adjugate * V

lemma bord_last {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) (j : Fin k) :
    bord V a (Fin.last m) j = a j := by
  unfold bord; rw [Matrix.of_apply, Fin.lastCases_last]

lemma bord_castSucc {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) (i : Fin m)
    (j : Fin k) : bord V a (Fin.castSucc i) j = V i j := by
  unfold bord; rw [Matrix.of_apply, Fin.lastCases_castSucc]

lemma gram_step {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) :
    (bord V a * (bord V a)ᵀ).det = a ⬝ᵥ Qm V *ᵥ a := by
  rw [det_bordered]
  have h1 : (bord V a * (bord V a)ᵀ) (Fin.last m) (Fin.last m) = a ⬝ᵥ a := by
    simp [Matrix.mul_apply, dotProduct, bord_last]
  have h2 : (bord V a * (bord V a)ᵀ).submatrix Fin.castSucc Fin.castSucc = V * Vᵀ := by
    ext i j
    simp [Matrix.mul_apply, bord_castSucc]
  have h3 : ∀ j, (bord V a * (bord V a)ᵀ) (Fin.last m) (Fin.castSucc j) = (V *ᵥ a) j := by
    intro j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, bord_last, bord_castSucc]
  have h4 : ∀ i, (bord V a * (bord V a)ᵀ) (Fin.castSucc i) (Fin.last m) = (V *ᵥ a) i := by
    intro i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, bord_last, bord_castSucc]
  simp only [h1, h2, h3, h4]
  have h5 : a ⬝ᵥ (Vᵀ * (V * Vᵀ).adjugate * V) *ᵥ a =
      (V *ᵥ a) ⬝ᵥ (V * Vᵀ).adjugate *ᵥ (V *ᵥ a) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  unfold Qm
  rw [Matrix.sub_mulVec, dotProduct_sub, h5, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma Qm_trace {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) :
    (Qm V).trace = (V * Vᵀ).det * ((k : ℝ) - m) := by
  unfold Qm
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.trace_smul,
    Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  ring

lemma Qm_sq {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) :
    Qm V * Qm V = (V * Vᵀ).det • Qm V := by
  have hX : (Vᵀ * (V * Vᵀ).adjugate * V) * (Vᵀ * (V * Vᵀ).adjugate * V) =
      (V * Vᵀ).det • (Vᵀ * (V * Vᵀ).adjugate * V) := by
    calc (Vᵀ * (V * Vᵀ).adjugate * V) * (Vᵀ * (V * Vᵀ).adjugate * V)
        = Vᵀ * (((V * Vᵀ).adjugate * (V * Vᵀ)) * (V * Vᵀ).adjugate) * V := by
          simp only [Matrix.mul_assoc]
      _ = (V * Vᵀ).det • (Vᵀ * (V * Vᵀ).adjugate * V) := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            Matrix.smul_mul]
  unfold Qm
  rw [sub_mul, mul_sub, mul_sub, hX]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub,
    smul_smul]
  abel

lemma Qm_transpose {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) : (Qm V)ᵀ = Qm V := by
  simp [Qm, Matrix.transpose_mul, Matrix.adjugate_transpose, Matrix.mul_assoc]

lemma inner_step {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) :
    ∫ a, ((bord V a) * (bord V a)ᵀ).det ^ 2 ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1) =
      ((k : ℝ) - m) * ((k : ℝ) - m + 2) * ((V * Vᵀ).det) ^ 2 := by
  simp_rw [gram_step]
  rw [quad_moment, Qm_transpose, Qm_sq, Matrix.trace_smul, Qm_trace]
  simp only [smul_eq_mul]
  ring


lemma integrable_poly {m k : ℕ} (F : MvPolynomial (Fin m × Fin k) ℝ) :
    Integrable (fun W : Fin m → Fin k → ℝ => MvPolynomial.eval (fun q => W q.1 q.2) F)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  have hev : (fun W : Fin m → Fin k → ℝ => MvPolynomial.eval (fun q => W q.1 q.2) F) =
      fun W => ∑ d ∈ F.support, F.coeff d * ∏ j, ∏ i, W j i ^ d (j, i) := by
    funext W
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Fintype.prod_prod_type]
  rw [hev]
  refine integrable_finsetSum _ (fun d _ => Integrable.const_mul ?_ _)
  exact Integrable.fintype_prod (f := fun j (row : Fin k → ℝ) => ∏ i, row i ^ d (j, i))
    (fun j => Integrable.fintype_prod (f := fun i (y : ℝ) => y ^ d (j, i))
      (fun i => integrable_gauss_pow _))

lemma integrable_gram (m k : ℕ) :
    Integrable (fun W : Fin m → Fin k → ℝ => (Matrix.of W * (Matrix.of W)ᵀ).det ^ 2)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  let Xm : Matrix (Fin m) (Fin k) (MvPolynomial (Fin m × Fin k) ℝ) :=
    Matrix.of fun j i => MvPolynomial.X (j, i)
  have h : ∀ W : Fin m → Fin k → ℝ, (Matrix.of W * (Matrix.of W)ᵀ).det ^ 2 =
      MvPolynomial.eval (fun q => W q.1 q.2) ((Xm * Xmᵀ).det ^ 2) := by
    intro W
    rw [map_pow, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
    congr 3 <;> ext j i <;> simp [Xm]
  simp_rw [h]
  exact integrable_poly _

lemma insertNth_eq_bord {m k : ℕ} (V : Fin m → Fin k → ℝ) (a : Fin k → ℝ) :
    Matrix.of (Fin.insertNth (α := fun _ => Fin k → ℝ) (Fin.last m) a V) =
      bord (Matrix.of V) a := by
  ext r l
  induction r using Fin.lastCases with
  | last => simp [bord_last]
  | cast i => simp [bord_castSucc]

lemma gram_moment (k : ℕ) : ∀ m : ℕ,
    ∫ W, (Matrix.of W * (Matrix.of W)ᵀ).det ^ 2
      ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1) =
      ∏ t ∈ Finset.range m, (((k : ℝ) - t) * ((k : ℝ) - t + 2))
  | 0 => by
    simp [Matrix.det_isEmpty]
  | m + 1 => by
    have ih := gram_moment k m
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin k → ℝ) (Fin.last m))
        (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin k => gaussianReal 0 1)
        ((Measure.pi fun _ : Fin k => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1)) :=
      measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => Measure.pi fun _ : Fin k => gaussianReal 0 1) (Fin.last m)
    have hfi := integrable_gram (m + 1) k
    have hfi' : Integrable (fun x => (Matrix.of ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) => Fin k → ℝ) (Fin.last m)).symm x) * (Matrix.of
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin k → ℝ)
          (Fin.last m)).symm x))ᵀ).det ^ 2)
        ((Measure.pi fun _ : Fin k => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 1)) :=
      (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hfi
    rw [← hmp.symm.integral_comp', integral_prod_symm _ hfi']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    simp_rw [insertNth_eq_bord, inner_step]
    rw [integral_const_mul, ih, Finset.prod_range_succ]
    ring


lemma measurePreserving_select {n k : ℕ} (P : Fin k → Fin n) (hP : Function.Injective P) :
    MeasurePreserving (fun g : Fin n → Fin k → ℝ => fun j => g (P j)) (vecLaw n k)
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  classical
  let p : Fin n → Prop := fun x => x ∈ Set.range P
  letI : Fintype (Subtype p) := Subtype.fintype p
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n => Measure.pi fun _ : Fin k => gaussianReal 0 1) p
  have h2 := (measurePreserving_fst).comp h1
  let e3 : Fin k ≃ Subtype p := Equiv.ofInjective P hP
  have h3 := (measurePreserving_piCongrLeft
    (fun _ : Subtype p => Measure.pi fun _ : Fin k => gaussianReal 0 1) e3).symm
  have h := h3.comp h2
  unfold vecLaw
  convert h using 1
  funext g j
  simp only [e3, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  simp
  rfl

lemma integral_Delta_reduce {n k : ℕ} {P : Fin k → Fin n} (hP : Function.Injective P) :
    ∫ g, Delta g P ^ 4 ∂(vecLaw n k) =
      ∫ W, (Matrix.of W).det ^ 4
        ∂(Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  have hmp := measurePreserving_select P hP
  have hD : ∀ g : Fin n → Fin k → ℝ, Delta g P = (Matrix.of fun j => g (P j)).det := by
    intro g
    unfold Delta
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hD]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  exact (Continuous.aestronglyMeasurable (by fun_prop))

lemma prod_formula (k : ℕ) :
    ∏ t ∈ Finset.range k, (((k : ℝ) - t) * ((k : ℝ) - t + 2)) =
      Kk k * (Nat.factorial k : ℝ) ^ 2 := by
  have h1 : ∏ t ∈ Finset.range k, (((k : ℝ) - t) * ((k : ℝ) - t + 2)) =
      ∏ t ∈ Finset.range k, (((t : ℝ) + 1) * ((t : ℝ) + 3)) := by
    rw [← Finset.prod_range_reflect (fun t : ℕ => ((t : ℝ) + 1) * ((t : ℝ) + 3)) k]
    refine Finset.prod_congr rfl (fun t ht => ?_)
    have ht' : t < k := Finset.mem_range.mp ht
    have : ((k - 1 - t : ℕ) : ℝ) = (k : ℝ) - 1 - t := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [this]
    ring
  rw [h1]
  clear h1
  unfold Kk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring


lemma fourth_moment (n : ℕ) (E : Finset (Fin n × Fin n)) (k : ℕ) (P : Fin k → Fin n)
    (hP : P ∈ paths n E k) :
    ∫ g, Delta g P ^ 4 ∂(vecLaw n k) = Kk k * (Nat.factorial k : ℝ) ^ 2 := by
  have hinj : Function.Injective P := (Finset.mem_filter.mp hP).2.1
  rw [integral_Delta_reduce hinj]
  have h4 : ∀ W : Fin k → Fin k → ℝ,
      (Matrix.of W).det ^ 4 = (Matrix.of W * (Matrix.of W).transpose).det ^ 2 := by
    intro W
    rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  simp_rw [h4]
  rw [gram_moment k k]
  exact prod_formula k

lemma Delta_eq_eval {n k : ℕ} (P : Fin k → Fin n) (g : Fin n → Fin k → ℝ) :
    Delta g P = MvPolynomial.eval (fun q => g q.1 q.2)
      (Matrix.of fun i j : Fin k => (MvPolynomial.X (P j, i) : MvPolynomial (Fin n × Fin k) ℝ)).det := by
  unfold Delta
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp

lemma integrable_Delta_pow {n k : ℕ} (P : Fin k → Fin n) (r : ℕ) :
    Integrable (fun g => Delta g P ^ r) (vecLaw n k) := by
  have h : (fun g : Fin n → Fin k → ℝ => Delta g P ^ r) = fun g : Fin n → Fin k → ℝ =>
      MvPolynomial.eval (fun q => g q.1 q.2) ((Matrix.of fun i j : Fin k =>
        (MvPolynomial.X (P j, i) : MvPolynomial (Fin n × Fin k) ℝ)).det ^ r) := by
    funext g
    rw [map_pow, Delta_eq_eval]
  rw [h]
  exact integrable_poly _

lemma integrable_sum_sq (n : ℕ) (E : Finset (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun g => (∑ P ∈ paths n E k, Delta g P ^ 2) ^ 2) (vecLaw n k) := by
  have h : (fun g : Fin n → Fin k → ℝ => (∑ P ∈ paths n E k, Delta g P ^ 2) ^ 2) =
      fun g : Fin n → Fin k → ℝ => MvPolynomial.eval (fun q => g q.1 q.2)
        ((∑ P ∈ paths n E k, (Matrix.of fun i j : Fin k =>
          (MvPolynomial.X (P j, i) : MvPolynomial (Fin n × Fin k) ℝ)).det ^ 2) ^ 2) := by
    funext g
    simp only [map_pow, map_sum, Delta_eq_eval]
  rw [h]
  exact integrable_poly _

end P2M_407f108f

open P2M_407f108f in
theorem solution (n : ℕ) (E : Finset (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun g => (∑ P ∈ paths n E k, Delta g P ^ 2) ^ 2) (vecLaw n k) ∧
      ∫ g, (∑ P ∈ paths n E k, Delta g P ^ 2) ^ 2 ∂(vecLaw n k) ≤
        Kk k * (Nat.factorial k : ℝ) ^ 2 * (N n E k : ℝ) ^ 2 := by
  have hint4 : ∀ P : Fin k → Fin n, Integrable (fun g => Delta g P ^ 4) (vecLaw n k) :=
    fun P => integrable_Delta_pow P 4
  refine ⟨integrable_sum_sq n E k, ?_⟩
  calc ∫ g, (∑ P ∈ paths n E k, Delta g P ^ 2) ^ 2 ∂(vecLaw n k)
      ≤ ∫ g, (N n E k : ℝ) * ∑ P ∈ paths n E k, Delta g P ^ 4 ∂(vecLaw n k) := by
        refine integral_mono (integrable_sum_sq n E k)
          ((integrable_finsetSum _ (fun P _ => hint4 P)).const_mul _) (fun g => ?_)
        have h := sq_sum_le_card_mul_sum_sq (s := paths n E k) (f := fun P => Delta g P ^ 2)
        simp only [← pow_mul] at h
        simpa [N] using h
    _ = (N n E k : ℝ) * ∑ P ∈ paths n E k, ∫ g, Delta g P ^ 4 ∂(vecLaw n k) := by
        rw [integral_const_mul, integral_finsetSum _ (fun P _ => hint4 P)]
    _ = (N n E k : ℝ) * ∑ P ∈ paths n E k, Kk k * (Nat.factorial k : ℝ) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl (fun P hP => fourth_moment n E k P hP)
    _ = Kk k * (Nat.factorial k : ℝ) ^ 2 * (N n E k : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [N]
        ring
