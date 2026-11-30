-- Prove2me | Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA
-- name    : AutobidSPPE_Lib_LA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:25.66334+00:00
-- url     : https://prove2.me/theorems/dc9e4011-0fd9-5d90-a4bc-6c0fdb24e5d0
-- title:
--   Autobidding SPPE library: ordered P-matrix determinant bounds and Cramer estimates
-- statement:
--   Supporting linear algebra (Chen–Morgenstern–Yang, Lemmas 2.8, 2.9, 2.13).
--
--   1. **Quantitative ordered $P$-criterion.** If $A\in\mathbb R^{m\times m}$ has $a_{ij}=-1$ for $i<j$, $\sum_{j\ne i}(a_{ij})_+\le1$ and margins $c_i=a_{ii}-\sum_{j\ne i}(-a_{ij})_+>0$, then $\det A\ge\prod_i c_i$. With strict inequalities this gives Lemma 2.8 ($A$ is a $P$-matrix).
--   2. **Principal minors of the spending Jacobian.** If $J$ satisfies the Euler identity $\sum_j J_{ij}y_j=s_i$, the upper-entry identity $J_{ij}y_j=-s_i$ whenever $y_j\ge y_i$, and the positive-part bound $\sum_{j\ne i}(J_{ij}y_j)_+\le s_i-s_i^2/y_i$, then $\det J_{II}\ge\prod_{i\in I}(s_i/y_i)^2$ for every index set $I$ on which $s_i>0$.
--   3. **Cramer bounds.** If $|A_{ij}|\le1$ then $|\det A|\le m!$, and $Ax=c$ implies $|x_i|\,|\det A|\le m!\,\|c\|_\infty$.
--   4. **Schur ratio.** If $x_k=1$, $x$ vanishes off $S\cup\{k\}$ and $(Jx)_i=0$ on $S$, then $(Jx)_k\det J_{SS}=\det J_{S\cup\{k\},S\cup\{k\}}$.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_09.hex_cf.Def_PriceRobust_Stability_ZPMatrix
section
namespace AutobidSPPE.FLA
open Matrix Finset
lemma sum_erase_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    ∑ j ∈ univ.erase i, f j = ∑ j, f j - f i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
lemma sum_erase_succ {m : ℕ} (f : Fin (m+1) → ℝ) (i : Fin m) :
    ∑ j ∈ univ.erase i.succ, f j = f 0 + ∑ j ∈ univ.erase i, f j.succ := by
  rw [sum_erase_univ, sum_erase_univ, Fin.sum_univ_succ]; ring
lemma sum_erase_zero {m : ℕ} (f : Fin (m+1) → ℝ) :
    ∑ j ∈ univ.erase 0, f j = ∑ j : Fin m, f j.succ := by
  rw [sum_erase_univ, Fin.sum_univ_succ]; ring
lemma det_schur_step {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hd : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (Matrix.of fun i j : Fin m => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ).det := by
  set c : Fin (m+1) → ℝ := fun i => if i = 0 then 0 else A i 0 / A 0 0 with hc
  set B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j => A i j - c i * A 0 j with hB
  have hB0 : ∀ j, B 0 j = A 0 j := by intro j; simp [hB, hc]
  have h1 : A.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc])
    intro i j; rw [hB0]; simp [hB]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := by
    intro i; simp only [hB, hc, Matrix.of_apply, Fin.succ_ne_zero, if_false]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, hB0, Fin.succAbove_zero]
  congr 2
lemma max_div_pos' (x p : ℝ) (hp : 0 < p) : max (x / p) 0 = max x 0 / p := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hp.le), zero_div]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hp.le)]
theorem det_ge_prod_margin_aux : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    (∀ i j : Fin m, i < j → A i j = -1) →
    (∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (A i j) 0 ≤ 1) →
    (∀ i : Fin m, 0 < A i i - ∑ j ∈ Finset.univ.erase i, max (-A i j) 0) →
    ∏ i, (A i i - ∑ j ∈ Finset.univ.erase i, max (-A i j) 0) ≤ A.det := by
  intro m
  induction m with
  | zero => intro A _ _ _; simp
  | succ m ih =>
    intro A hup hpos hmarg
    set d := A 0 0 with hd_def
    have hrow0 : ∑ j ∈ Finset.univ.erase (0 : Fin (m+1)), max (-A 0 j) 0 = m := by
      rw [sum_erase_zero]
      have : ∀ j : Fin m, max (-A 0 j.succ) 0 = 1 := by
        intro j; rw [hup 0 j.succ (Fin.succ_pos j)]; norm_num
      simp [this]
    have hc0 := hmarg 0
    rw [hrow0] at hc0
    have hdpos : 0 < d := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    set h : Fin m → ℝ := fun i => A i.succ 0 / d with hh
    have hcard : ∀ i : Fin m, (((Finset.univ.erase i).card : ℕ) : ℝ) + 1 = m := by
      intro i
      have := Finset.card_erase_add_one (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have ha_le : ∀ i : Fin m, max (A i.succ 0) 0 + ∑ j ∈ Finset.univ.erase i, max (A i.succ j.succ) 0 ≤ 1 := by
      intro i; have := hpos i.succ; rwa [sum_erase_succ] at this
    have hsum_nn : ∀ i : Fin m, 0 ≤ ∑ j ∈ Finset.univ.erase i, max (A i.succ j.succ) 0 :=
      fun i => Finset.sum_nonneg (fun j _ => le_max_right _ _)
    have hm1 : ∀ i : Fin m, (1 : ℝ) ≤ m := by
      intro i; have := i.pos; exact_mod_cast this
    have hh1 : ∀ i : Fin m, 0 < 1 - h i := by
      intro i
      have h1 := ha_le i; have h2 := hsum_nn i; have h3 := hm1 i
      have ha1 : A i.succ 0 ≤ 1 := by linarith [le_max_left (A i.succ 0) 0]
      have : h i < 1 := by
        rw [hh]; simp only
        rw [div_lt_one hdpos]; linarith
      linarith
    have had : ∀ i : Fin m, A i.succ 0 = h i * d := by
      intro i; rw [hh]; simp only; field_simp
    set A' : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => (A i.succ j.succ + h i) / (1 - h i) with hA'
    have hdet : A.det = d * ((∏ i, (1 - h i)) * A'.det) := by
      rw [det_schur_step A hdpos.ne', ← Matrix.det_mul_column]
      congr 2
      ext i j
      simp only [Matrix.of_apply, hA']
      rw [hup 0 j.succ (Fin.succ_pos j)]
      field_simp [(hh1 i).ne']
      simp [hh]; ring
    have hup' : ∀ i j : Fin m, i < j → A' i j = -1 := by
      intro i j hij
      simp only [hA', Matrix.of_apply]
      rw [hup _ _ (Fin.succ_lt_succ_iff.mpr hij)]
      field_simp [(hh1 i).ne']; ring
    have hpos' : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (A' i j) 0 ≤ 1 := by
      intro i
      simp only [hA', Matrix.of_apply]
      simp_rw [max_div_pos' _ _ (hh1 i)]
      rw [← Finset.sum_div, div_le_one (hh1 i)]
      have hb : ∑ j ∈ Finset.univ.erase i, max (A i.succ j.succ + h i) 0 ≤
          ∑ j ∈ Finset.univ.erase i, (max (A i.succ j.succ) 0 + max (h i) 0) := by
        apply Finset.sum_le_sum; intro j _
        exact max_le (by linarith [le_max_left (A i.succ j.succ) 0, le_max_left (h i) 0])
          (by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb
      have h1 := ha_le i; have h2 := hcard i
      rcases le_total 0 (h i) with hn | hn
      · rw [max_eq_left hn] at hb
        have hA0 : max (A i.succ 0) 0 = h i * d := by
          rw [had, max_eq_left (mul_nonneg hn hdpos.le)]
        rw [hA0] at h1
        have : (((Finset.univ.erase i).card : ℕ) : ℝ) * h i + h i ≤ h i * d := by
          have : ((m : ℝ)) * h i ≤ d * h i := mul_le_mul_of_nonneg_right (by linarith) hn
          nlinarith
        linarith
      · rw [max_eq_right hn] at hb
        linarith [le_max_right (A i.succ 0) 0]
    have hmarg_rel : ∀ i : Fin m,
        A i.succ i.succ - ∑ j ∈ Finset.univ.erase i.succ, max (-A i.succ j) 0 ≤
          (1 - h i) * (A' i i - ∑ j ∈ Finset.univ.erase i, max (-A' i j) 0) := by
      intro i
      rw [sum_erase_succ]
      simp only [hA', Matrix.of_apply]
      have hneg : ∀ j : Fin m, max (-((A i.succ j.succ + h i) / (1 - h i))) 0 =
          max (-(A i.succ j.succ + h i)) 0 / (1 - h i) := by
        intro j; rw [← max_div_pos' _ _ (hh1 i), neg_div]
      simp_rw [hneg]
      rw [← Finset.sum_div, mul_sub, mul_div_cancel₀ _ (hh1 i).ne', mul_div_cancel₀ _ (hh1 i).ne']
      have hb : ∑ j ∈ Finset.univ.erase i, max (-(A i.succ j.succ + h i)) 0 ≤
          ∑ j ∈ Finset.univ.erase i, (max (-A i.succ j.succ) 0 + max (-h i) 0) := by
        apply Finset.sum_le_sum; intro j _
        exact max_le (by linarith [le_max_left (-A i.succ j.succ) 0, le_max_left (-h i) 0])
          (by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb
      have h2 := hcard i
      rcases le_total 0 (h i) with hn | hn
      · rw [max_eq_right (by linarith : -h i ≤ 0)] at hb
        have : max (-A i.succ 0) 0 = 0 := by
          rw [had]; exact max_eq_right (by nlinarith)
        rw [this]; linarith
      · rw [max_eq_left (by linarith : 0 ≤ -h i)] at hb
        have : max (-A i.succ 0) 0 = -(h i * d) := by
          rw [had]; exact max_eq_left (by nlinarith)
        rw [this]
        have : (((Finset.univ.erase i).card : ℕ) : ℝ) * (-h i) ≤ h i - h i * d := by
          have : ((m : ℝ) - d) * h i ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hn
          have e : (((Finset.univ.erase i).card : ℕ) : ℝ) = m - 1 := by linarith
          rw [e]; nlinarith
        linarith
    have hmarg' : ∀ i : Fin m, 0 < A' i i - ∑ j ∈ Finset.univ.erase i, max (-A' i j) 0 := by
      intro i
      have h1 := hmarg_rel i; have h2 := hmarg i.succ; have h3 := hh1 i
      by_contra hc; push Not at hc
      have : (1 - h i) * (A' i i - ∑ j ∈ Finset.univ.erase i, max (-A' i j) 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h3.le hc
      linarith
    have hIH := ih A' hup' hpos' hmarg'
    rw [hdet, Fin.prod_univ_succ]
    have hprod : ∏ i : Fin m, (A i.succ i.succ - ∑ j ∈ Finset.univ.erase i.succ, max (-A i.succ j) 0) ≤
        ∏ i : Fin m, ((1 - h i) * (A' i i - ∑ j ∈ Finset.univ.erase i, max (-A' i j) 0)) := by
      apply Finset.prod_le_prod
      · intro i _; exact (hmarg i.succ).le
      · intro i _; exact hmarg_rel i
    rw [Finset.prod_mul_distrib] at hprod
    have hP1 : 0 ≤ ∏ i : Fin m, (1 - h i) := Finset.prod_nonneg (fun i _ => (hh1 i).le)
    have hcd : A 0 0 - ∑ j ∈ Finset.univ.erase (0 : Fin (m+1)), max (-A 0 j) 0 ≤ d := by
      rw [hrow0]; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hP2 : 0 ≤ ∏ i : Fin m, (A i.succ i.succ - ∑ j ∈ Finset.univ.erase i.succ, max (-A i.succ j) 0) :=
      Finset.prod_nonneg (fun i _ => (hmarg i.succ).le)
    calc _ ≤ d * ∏ i : Fin m, (A i.succ i.succ - ∑ j ∈ Finset.univ.erase i.succ, max (-A i.succ j) 0) :=
          mul_le_mul_of_nonneg_right hcd hP2
      _ ≤ d * ((∏ i, (1 - h i)) * ∏ i, (A' i i - ∑ j ∈ Finset.univ.erase i, max (-A' i j) 0)) :=
          mul_le_mul_of_nonneg_left hprod hdpos.le
      _ ≤ d * ((∏ i, (1 - h i)) * A'.det) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIH hP1) hdpos.le
lemma abs_det_le_col {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hA : ∀ i j, |A i j| ≤ b j) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ j, b j := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, A (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ j, b j := by
        apply Finset.sum_le_sum; intro σ _
        have h1 : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1, Finset.abs_prod]
        exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hA _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
lemma det_eq_mul_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℝ) (k : ι)
    (hN : ∀ i, i ≠ k → N i k = 0) :
    N.det = N k k * (N.submatrix (fun j : {j // j ≠ k} => (j : ι))
      (fun j : {j // j ≠ k} => (j : ι))).det := by
  classical
  let e : {j // j = k} ⊕ {j // ¬ j = k} ≃ ι := Equiv.sumCompl (fun j => j = k)
  rw [← Matrix.det_submatrix_equiv_self e N, ← Matrix.fromBlocks_toBlocks (N.submatrix e e)]
  have h21 : (N.submatrix e e).toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply]
    have hj : (e (Sum.inl j) : ι) = k := j.2
    have hi : (e (Sum.inr i) : ι) ≠ k := i.2
    rw [hj]; exact hN _ hi
  rw [h21, Matrix.det_fromBlocks_zero₂₁]
  haveI : Unique {j // j = k} := ⟨⟨⟨k, rfl⟩⟩, fun j => Subtype.ext j.2⟩
  rw [Matrix.det_unique]
  congr 1
  show N (e (Sum.inl default)) (e (Sum.inl default)) = N k k
  have h : (e (Sum.inl default) : ι) = k := (default : {j // j = k}).2
  rw [h]
lemma det_smul_eq_cramer {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.det • x = A.cramer (A.mulVec x) := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
theorem cramer_bound' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (x c : ι → ℝ) (hx : A.mulVec x = c) (i : ι) :
    |x i| * |A.det| ≤ (Fintype.card ι).factorial * ‖c‖ := by
  have h1 := congrFun (det_smul_eq_cramer A x) i
  rw [hx, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h1
  rw [mul_comm, ← abs_mul, h1]
  have := abs_det_le_col (A.updateCol i c) (fun j => if j = i then ‖c‖ else 1)
    (fun j => by split_ifs <;> positivity)
    (fun r j => by
      rw [Matrix.updateCol_apply]
      split_ifs with h
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm c r
      · exact hA r j)
  rwa [Finset.prod_ite_eq' Finset.univ i (fun _ => ‖c‖), if_pos (Finset.mem_univ _)] at this
theorem schur_det' {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (k : Fin n)
    (hk : k ∉ S) (x : Fin n → ℝ) (hxk : x k = 1) (hx0 : ∀ j, j ∉ S → j ≠ k → x j = 0)
    (hrow : ∀ i ∈ S, J.mulVec x i = 0) :
    J.mulVec x k * (J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n))).det =
      (J.submatrix (fun x : (insert k S : Finset (Fin n)) => (x : Fin n))
        (fun x : (insert k S : Finset (Fin n)) => (x : Fin n))).det := by
  set T : Finset (Fin n) := insert k S with hT
  set M := J.submatrix (fun x : T => (x : Fin n)) (fun x : T => (x : Fin n)) with hM
  set kk : T := ⟨k, Finset.mem_insert_self k S⟩
  set σ := J.mulVec x k
  let x' : T → ℝ := fun j => x j
  have hMx : ∀ r : T, M.mulVec x' r = J.mulVec x r := by
    intro r
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.submatrix_apply, x']
    rw [Finset.sum_coe_sort T (fun j => J r j * x j)]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self k S)
    rw [hx0 j hjS hjk, mul_zero]
  have hMx' : M.mulVec x' = σ • Pi.single kk 1 := by
    ext r
    rw [hMx]
    by_cases hr : r = kk
    · subst hr; simp [σ]; rfl
    · have hrS : (r : Fin n) ∈ S := by
        rcases Finset.mem_insert.mp r.2 with h | h
        · exact absurd (Subtype.ext h) hr
        · exact h
      rw [hrow _ hrS]; simp [Pi.single_apply, hr]
  have h1 := congrFun (det_smul_eq_cramer M x') kk
  rw [hMx', Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h1
  have hx'k : x' kk = 1 := hxk
  rw [hx'k, mul_one, Matrix.det_updateCol_smul] at h1
  rw [h1]
  congr 1
  rw [det_eq_mul_minor _ kk (fun i hi => by simp [Matrix.updateCol_apply, Pi.single_apply, hi])]
  simp only [Matrix.updateCol_self, Pi.single_eq_same, one_mul]
  let f : {j : T // j ≠ kk} ≃ S :=
    { toFun := fun j => ⟨j.1.1, by
          rcases Finset.mem_insert.mp j.1.2 with h | h
          · exact absurd (Subtype.ext h) j.2
          · exact h⟩
      invFun := fun j => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, fun h => hk (by
          have h2 : (j : Fin n) = k := congrArg Subtype.val h
          rw [← h2]; exact j.2)⟩
      left_inv := fun j => by rfl
      right_inv := fun j => by rfl }
  rw [← Matrix.det_submatrix_equiv_self f]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.updateCol_apply, hM]
  rw [if_neg b.2]
  rfl
lemma sum_erase_emb_le {k m : ℕ} (f : Fin k ↪ Fin m) (g : Fin m → ℝ) (hg : ∀ j, 0 ≤ g j)
    (i : Fin k) : ∑ j ∈ univ.erase i, g (f j) ≤ ∑ j ∈ univ.erase (f i), g j := by
  rw [← Finset.sum_map (univ.erase i) f g]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_erase] at hx
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨fun h => ha (f.injective h), Finset.mem_univ _⟩
  · intro j _ _; exact hg j
lemma add_max_neg (x : ℝ) : x + max (-x) 0 = max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring
theorem det_jac_ge_mono {n : ℕ} (y s : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hy : ∀ j, 0 < y j) (hmono : Monotone y)
    (hE : ∀ i, ∑ j, J i j * y j = s i)
    (hU : ∀ i j, j ≠ i → y i ≤ y j → J i j * y j = - s i)
    (hP : ∀ i, ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 ≤ s i - s i ^ 2 / y i)
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, 0 < s i) :
    ∏ i ∈ I, (s i / y i) ^ 2 ≤
      (J.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det := by
  set k := I.card
  let e := I.orderIsoOfFin (rfl : I.card = k)
  let f : Fin k ↪ Fin n := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ a, f a = (e a : Fin n) := fun a => rfl
  have hfI : ∀ a, f a ∈ I := fun a => (e a).2
  have hdet : (J.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det =
      (J.submatrix f f).det :=
    (Matrix.det_submatrix_equiv_self e.toEquiv _).symm
  have hprod : ∀ g : Fin n → ℝ, ∏ i ∈ I, g i = ∏ a, g (f a) := by
    intro g
    rw [← Finset.prod_coe_sort I g]
    exact (Equiv.prod_comp e.toEquiv (fun x : I => g x)).symm
  rw [hdet, hprod]
  have hs : ∀ a, 0 < s (f a) := fun a => hI _ (hfI a)
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => (1 / s (f a)) * (y (f b) * J (f a) (f b))
  have hBdet : B.det = (∏ a, 1 / s (f a)) * ((∏ b, y (f b)) * (J.submatrix f f).det) := by
    have : B = Matrix.of fun a b => (1 / s (f a)) *
        (Matrix.of fun a b => y (f b) * (J.submatrix f f) a b) a b := rfl
    rw [this, Matrix.det_mul_column, Matrix.det_mul_row]
  have hBab : ∀ a b, B a b = J (f a) (f b) * y (f b) / s (f a) := by
    intro a b; simp only [B, Matrix.of_apply]; ring
  have hBup : ∀ a b : Fin k, a < b → B a b = -1 := by
    intro a b hab
    have hlt : f a < f b := by
      rw [hf, hf]; exact Subtype.coe_lt_coe.mpr (e.strictMono hab)
    rw [hBab, hU _ _ (ne_of_gt hlt) (hmono hlt.le)]
    field_simp [(hs a).ne']
  have hBpos : ∀ a, ∑ b ∈ Finset.univ.erase a, max (B a b) 0 ≤ 1 - s (f a) / y (f a) := by
    intro a
    simp_rw [hBab]
    simp_rw [max_div_pos' _ _ (hs a)]
    rw [← Finset.sum_div, div_le_iff₀ (hs a)]
    have h1 := sum_erase_emb_le f (fun j => max (J (f a) j * y j) 0) (fun j => le_max_right _ _) a
    have h2 := hP (f a)
    have : (1 - s (f a) / y (f a)) * s (f a) = s (f a) - s (f a) ^ 2 / y (f a) := by
      field_simp [(hy (f a)).ne']
    rw [this]; linarith
  have hBmarg : ∀ a, s (f a) / y (f a) ≤
      B a a - ∑ b ∈ Finset.univ.erase a, max (-B a b) 0 := by
    intro a
    simp_rw [hBab]
    have hneg : ∀ b, max (-(J (f a) (f b) * y (f b) / s (f a))) 0 =
        max (-(J (f a) (f b) * y (f b))) 0 / s (f a) := by
      intro b; rw [← max_div_pos' _ _ (hs a), neg_div]
    simp_rw [hneg]
    rw [← Finset.sum_div, ← sub_div, le_div_iff₀ (hs a)]
    have h1 := sum_erase_emb_le f (fun j => max (-(J (f a) j * y j)) 0)
      (fun j => le_max_right _ _) a
    have h2 := hP (f a)
    have h3 := hE (f a)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f a))] at h3
    have h4 : ∑ j ∈ Finset.univ.erase (f a), (J (f a) j * y j + max (-(J (f a) j * y j)) 0) =
        ∑ j ∈ Finset.univ.erase (f a), max (J (f a) j * y j) 0 :=
      Finset.sum_congr rfl (fun j _ => add_max_neg _)
    rw [Finset.sum_add_distrib] at h4
    have : s (f a) / y (f a) * s (f a) = s (f a) ^ 2 / y (f a) := by ring
    rw [this]; linarith
  have hmain := det_ge_prod_margin_aux k B hBup
    (fun a => by
      have := hBpos a
      have : 0 < s (f a) / y (f a) := div_pos (hs a) (hy _)
      linarith)
    (fun a => lt_of_lt_of_le (div_pos (hs a) (hy _)) (hBmarg a))
  have hge : ∏ a, s (f a) / y (f a) ≤ B.det :=
    le_trans (Finset.prod_le_prod (fun a _ => (div_pos (hs a) (hy _)).le)
      (fun a _ => hBmarg a)) hmain
  have hSpos : 0 < ∏ a, s (f a) := Finset.prod_pos (fun a _ => hs a)
  have hYpos : 0 < ∏ a, y (f a) := Finset.prod_pos (fun a _ => hy _)
  have hinv : (∏ a, 1 / s (f a)) * ∏ a, s (f a) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun a _ => by field_simp [(hs a).ne'])
  have hJ : (J.submatrix f f).det = B.det * (∏ a, s (f a)) / ∏ a, y (f a) := by
    rw [hBdet, eq_div_iff hYpos.ne']
    calc (J.submatrix f f).det * ∏ a, y (f a)
        = ((∏ a, 1 / s (f a)) * ∏ a, s (f a)) * ((∏ a, y (f a)) * (J.submatrix f f).det) := by
          rw [hinv]; ring
      _ = _ := by ring
  have hsq : ∏ a, (s (f a) / y (f a)) ^ 2 =
      (∏ a, s (f a) / y (f a)) * (∏ a, s (f a)) / ∏ a, y (f a) := by
    rw [eq_div_iff hYpos.ne', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    field_simp [(hy (f a)).ne']
  rw [hsq, hJ]
  apply div_le_div_of_nonneg_right _ hYpos.le
  exact mul_le_mul_of_nonneg_right hge hSpos.le
end AutobidSPPE.FLA
namespace AutobidSPPE
theorem det_ge_prod_margin {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hup : ∀ i j : Fin m, i < j → A i j = -1)
    (hpos : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (A i j) 0 ≤ 1)
    (hmarg : ∀ i : Fin m, 0 < A i i - ∑ j ∈ Finset.univ.erase i, max (-A i j) 0) :
    ∏ i, (A i i - ∑ j ∈ Finset.univ.erase i, max (-A i j) 0) ≤ A.det :=
  FLA.det_ge_prod_margin_aux m A hup hpos hmarg
theorem lemma_2_8_core {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hup : ∀ i j : Fin m, i < j → A i j = -1)
    (hpos : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (A i j) 0 < 1)
    (hdiag : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, max (-A i j) 0 < A i i) :
    PriceRobust.Stability.IsPMatrix A := by
  intro S hS
  set k := S.card
  let e := S.orderIsoOfFin (rfl : S.card = k)
  let f : Fin k ↪ Fin m := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ a, f a = (e a : Fin m) := fun a => rfl
  have hdet : (A.submatrix (fun x : S => (x : Fin m)) (fun x : S => (x : Fin m))).det =
      (A.submatrix f f).det :=
    (Matrix.det_submatrix_equiv_self e.toEquiv _).symm
  rw [hdet]
  have hup' : ∀ a b : Fin k, a < b → A.submatrix f f a b = -1 := by
    intro a b hab
    have hlt : f a < f b := by
      rw [hf, hf]; exact Subtype.coe_lt_coe.mpr (e.strictMono hab)
    exact hup _ _ hlt
  have hpos' : ∀ a : Fin k, ∑ b ∈ Finset.univ.erase a, max (A.submatrix f f a b) 0 ≤ 1 := by
    intro a
    have := FLA.sum_erase_emb_le f (fun j => max (A (f a) j) 0) (fun j => le_max_right _ _) a
    exact le_trans this (hpos (f a)).le
  have hmarg' : ∀ a : Fin k, 0 < A.submatrix f f a a -
      ∑ b ∈ Finset.univ.erase a, max (-A.submatrix f f a b) 0 := by
    intro a
    have := FLA.sum_erase_emb_le f (fun j => max (-A (f a) j) 0) (fun j => le_max_right _ _) a
    have h2 := hdiag (f a)
    simp only [Matrix.submatrix_apply]
    linarith
  have hmain := FLA.det_ge_prod_margin_aux k (A.submatrix f f) hup' hpos' hmarg'
  exact lt_of_lt_of_le (Finset.prod_pos (fun a _ => hmarg' a)) hmain
theorem det_jac_ge {n : ℕ} (y s : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hy : ∀ j, 0 < y j)
    (hE : ∀ i, ∑ j, J i j * y j = s i)
    (hU : ∀ i j, j ≠ i → y i ≤ y j → J i j * y j = - s i)
    (hP : ∀ i, ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 ≤ s i - s i ^ 2 / y i)
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, 0 < s i) :
    ∏ i ∈ I, (s i / y i) ^ 2 ≤
      (J.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det := by
  set π := Tuple.sort y
  have hmono : Monotone (y ∘ π) := Tuple.monotone_sort y
  let I' : Finset (Fin n) := I.map π.symm.toEmbedding
  have hmem : ∀ i, i ∈ I' ↔ π i ∈ I := by
    intro i; simp [I', Finset.mem_map_equiv]
  have h := FLA.det_jac_ge_mono (y ∘ π) (s ∘ π) (J.submatrix π π) (fun j => hy _) hmono
    (fun i => by
      simp only [Function.comp, Matrix.submatrix_apply]
      rw [← hE (π i)]
      exact Equiv.sum_comp π (fun j => J (π i) j * y j))
    (fun i j hji hij => hU (π i) (π j) (fun h => hji (π.injective h)) hij)
    (fun i => by
      simp only [Function.comp, Matrix.submatrix_apply]
      rw [FLA.sum_erase_univ, Equiv.sum_comp π (fun j => max (J (π i) j * y j) 0)]
      have := hP (π i)
      rw [FLA.sum_erase_univ] at this
      exact this)
    I' (fun i hi => hI _ ((hmem i).mp hi))
  have hprod : ∏ i ∈ I', ((s ∘ π) i / (y ∘ π) i) ^ 2 = ∏ i ∈ I, (s i / y i) ^ 2 := by
    simp only [I', Finset.prod_map, Function.comp, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  rw [hprod] at h
  refine le_trans h (le_of_eq ?_)
  let φ : I' ≃ I := Equiv.subtypeEquiv π (fun i => hmem i)
  rw [← Matrix.det_submatrix_equiv_self φ]
  rfl
theorem abs_det_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (Fintype.card ι).factorial := by
  have := FLA.abs_det_le_col A (fun _ => 1) (fun _ => zero_le_one) hA
  simpa using this
theorem cramer_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (x c : ι → ℝ) (hx : A.mulVec x = c) (i : ι) :
    |x i| * |A.det| ≤ (Fintype.card ι).factorial * ‖c‖ :=
  FLA.cramer_bound' A hA x c hx i
theorem schur_det {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (k : Fin n)
    (hk : k ∉ S) (x : Fin n → ℝ) (hxk : x k = 1) (hx0 : ∀ j, j ∉ S → j ≠ k → x j = 0)
    (hrow : ∀ i ∈ S, J.mulVec x i = 0) :
    J.mulVec x k * (J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n))).det =
      (J.submatrix (fun x : (insert k S : Finset (Fin n)) => (x : Fin n))
        (fun x : (insert k S : Finset (Fin n)) => (x : Fin n))).det :=
  FLA.schur_det' J S k hk x hxk hx0 hrow
end AutobidSPPE
end


