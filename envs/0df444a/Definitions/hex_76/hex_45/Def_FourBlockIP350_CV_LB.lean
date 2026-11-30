-- Prove2me | Definitions.hex_76.hex_45.Def_FourBlockIP350_CV_LB
-- name    : FourBlockIP350_CV_LB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:15.007846+00:00
-- url     : https://prove2.me/theorems/7645fdfc-fa09-4e7a-b99b-1c5a056293ca
-- title:
--   Convic minimization: LLL facts
-- statement:
--   LLL facts for the convic minimization algorithm (VGZC20 with the KZ basis replaced by an LLL-reduced basis).
--
--   1. The transformation $H$ returned by the LLL step is unimodular, with integral inverse $H^{-1}$.
--   2. Defect bound: $\prod_i \|B^{-1}h_i\| \le 2^{m^2}|\det B^{-1}|$.
--   3. In a thin step, the number of child hyperplanes $\alpha$ is bounded explicitly.
--   4. Thin cover: every lattice point of the ellipsoid lies in one of the child sections.
--   5. Arithmetic facts relating the padding length $\mathrm{convNeed}(d)$ to the step and branching bounds.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
import Theorems.hex_d9.hex_d2.Thm_ChvatalOneHard398_SAT_lll_reduced_columns
import Theorems.hex_f5.hex_fa.Thm_InfoLossLAR_WorstCase_NativeLLL_basis_lattice_eq
section
namespace FourBlockIP350.CV.LB
open Matrix InnerProductSpace
noncomputable def colE {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => C i j)
theorem colE_apply {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) : colE C j i = C i j := rfl
theorem norm_colE_sq {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    ‖colE C j‖ ^ 2 = ∑ i, C i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl
theorem basisFun_det_colE {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det (colE C) = C.det := by
  rw [Module.Basis.det_apply]
  congr 1
theorem det_split {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (e : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) :
    |C.det| = |e.toBasis.det (colE C)| := by
  have h2 : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det (colE C) =
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det e.toBasis * e.toBasis.det (colE C) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  have h3 := (EuclideanSpace.basisFun (Fin m) ℝ).det_to_matrix_orthonormalBasis e
  rw [basisFun_det_colE] at h2
  rw [OrthonormalBasis.coe_toBasis] at h2
  rw [h2, abs_mul, ← Real.norm_eq_abs, h3, one_mul]
theorem hadamard {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) : |C.det| ≤ ∏ j, ‖colE C j‖ := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by simp
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h (colE C)
  rw [det_split C e, InnerProductSpace.gramSchmidtOrthonormalBasis_det h (colE C), Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  calc |inner ℝ (e j) (colE C j)| ≤ ‖e j‖ * ‖colE C j‖ := abs_real_inner_le_norm _ _
    _ = ‖colE C j‖ := by rw [e.orthonormal.1 j, one_mul]
theorem hadamard_sq {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    C.det ^ 2 ≤ ∏ j, ‖colE C j‖ ^ 2 := by
  rw [Finset.prod_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hadamard C) 2
theorem inner_gs_self {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    inner ℝ (gramSchmidt ℝ f k) (f k) = ‖gramSchmidt ℝ f k‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ f k]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  rw [Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.1 hi).ne', mul_zero]
theorem abs_det_eq_prod_gs {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (hg : ∀ k, gramSchmidt ℝ (colE C) k ≠ 0) :
    |C.det| = ∏ k, ‖gramSchmidt ℝ (colE C) k‖ := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by simp
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h (colE C)
  rw [det_split C e, InnerProductSpace.gramSchmidtOrthonormalBasis_det h (colE C), Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro k _
  have hn : gramSchmidtNormed ℝ (colE C) k ≠ 0 := by
    have := hg k
    simp only [gramSchmidtNormed, ne_eq, smul_eq_zero, inv_eq_zero, not_or]
    exact ⟨by simpa using this, this⟩
  have hpos : 0 < ‖gramSchmidt ℝ (colE C) k‖ := norm_pos_iff.2 (hg k)
  rw [gramSchmidtOrthonormalBasis_apply h hn, gramSchmidtNormed, real_inner_smul_left,
    inner_gs_self]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [abs_of_nonneg (by positivity)]
  field_simp
theorem geom_aux (k : ℕ) : (∑ i ∈ Finset.range k, (2 : ℝ) ^ (k - i)) + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega]
    have : ∑ i ∈ Finset.range k, (2 : ℝ) ^ (k + 1 - i) = 2 * ∑ i ∈ Finset.range k, (2 : ℝ) ^ (k - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show k + 1 - i = (k - i) + 1 by have := Finset.mem_range.1 hi; omega, pow_succ]; ring
    rw [this, pow_succ (2:ℝ) (k + 1)]
    linarith
theorem geom_fin {m : ℕ} (k : Fin m) :
    (∑ i ∈ Finset.Iio k, (2 : ℝ) ^ ((k : ℕ) - (i : ℕ))) + 2 ≤ 2 ^ ((k : ℕ) + 1) := by
  have : ∑ i ∈ Finset.Iio k, (2 : ℝ) ^ ((k : ℕ) - (i : ℕ)) =
      ∑ i ∈ Finset.range k, (2 : ℝ) ^ ((k : ℕ) - i) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]; rfl
  rw [this]; exact geom_aux k
theorem lll_defect {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.det ≠ 0) :
    ∏ k, ‖colE ((InfoLossLAR.WorstCase.NativeLLL.basis A).map (Int.cast : ℤ → ℝ)) k‖ ^ 2 ≤
      2 ^ (2 * m ^ 2) * (((InfoLossLAR.WorstCase.NativeLLL.basis A).det : ℤ) : ℝ) ^ 2 := by
  set b := InfoLossLAR.WorstCase.NativeLLL.basis A
  set C : Matrix (Fin m) (Fin m) ℝ := b.map (Int.cast : ℤ → ℝ)
  set f := colE C
  set g := gramSchmidt ℝ f
  obtain ⟨_, hred⟩ := ChvatalOneHard398.SAT.lll_reduced_columns hm A hA
  obtain ⟨hne, hsize, hlov⟩ := hred g (fun j k hjk => gramSchmidt_orthogonal ℝ f hjk) (by
    intro k
    show f k - g k ∈ _
    rw [gramSchmidt_def'' ℝ f k, add_sub_cancel_left]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_Iio.1 hi, rfl⟩)))
  have hstep : ∀ (j : ℕ) (h : j + 1 < m), ‖g ⟨j, by omega⟩‖ ≤ 2 * ‖g ⟨j + 1, h⟩‖ := by
    intro j h
    have h1 := hlov ⟨j, by omega⟩ h
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)]
    nlinarith [norm_nonneg (g ⟨j + 1, h⟩)]
  have hchain : ∀ (d j : ℕ) (h : j + d < m), ‖g ⟨j, by omega⟩‖ ≤ 2 ^ d * ‖g ⟨j + d, h⟩‖ := by
    intro d
    induction d with
    | zero => intro j h; simp
    | succ d ih =>
      intro j h
      have a1 := hstep j (by omega)
      have a2 := ih (j + 1) (by omega)
      have e : (⟨j + 1 + d, by omega⟩ : Fin m) = ⟨j + (d + 1), h⟩ := by
        ext; simp; omega
      rw [e] at a2
      calc ‖g ⟨j, by omega⟩‖ ≤ 2 * ‖g ⟨j + 1, by omega⟩‖ := a1
        _ ≤ 2 * (2 ^ d * ‖g ⟨j + (d + 1), h⟩‖) := by gcongr
        _ = 2 ^ (d + 1) * ‖g ⟨j + (d + 1), h⟩‖ := by ring
  have hle : ∀ i k : Fin m, i < k → ‖g i‖ ≤ 2 ^ ((k : ℕ) - (i : ℕ)) * ‖g k‖ := by
    intro i k hik
    have := hchain ((k : ℕ) - (i : ℕ)) i (by omega)
    have e : (⟨(i : ℕ) + ((k : ℕ) - (i : ℕ)), by omega⟩ : Fin m) = k := by
      ext; simp; have : (i : ℕ) < k := hik; omega
    rwa [e] at this
  have hcol : ∀ k : Fin m, ‖f k‖ ≤ 2 ^ m * ‖g k‖ := by
    intro k
    have hdef : f k = g k + ∑ i ∈ Finset.Iio k, (inner ℝ (g i) (f k) / ‖g i‖ ^ 2) • g i :=
      gramSchmidt_def'' ℝ f k
    have hterm : ∀ i ∈ Finset.Iio k,
        ‖(inner ℝ (g i) (f k) / (‖g i‖ : ℝ) ^ 2) • g i‖ ≤ 2 ^ ((k : ℕ) - (i : ℕ)) / 2 * ‖g k‖ := by
      intro i hi
      have hik : i < k := Finset.mem_Iio.1 hi
      have hp : 0 < ‖g i‖ := norm_pos_iff.2 (hne i)
      have hs := hsize i k hik
      rw [real_inner_comm] at hs
      change |inner ℝ (g i) (f k)| ≤ _ at hs
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖g i‖ ^ 2)]
      have : |inner ℝ (g i) (f k)| / ‖g i‖ ^ 2 * ‖g i‖ ≤ ‖g i‖ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
      have h2 := hle i k hik
      calc _ ≤ ‖g i‖ / 2 := this
        _ ≤ 2 ^ ((k : ℕ) - (i : ℕ)) * ‖g k‖ / 2 := by linarith
        _ = _ := by ring
    have hsum := geom_fin k
    calc ‖f k‖ = ‖g k + ∑ i ∈ Finset.Iio k, (inner ℝ (g i) (f k) / (‖g i‖ : ℝ) ^ 2) • g i‖ := by
          rw [← hdef]
      _ ≤ ‖g k‖ + ∑ i ∈ Finset.Iio k, ‖(inner ℝ (g i) (f k) / (‖g i‖ : ℝ) ^ 2) • g i‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ ‖g k‖ + ∑ i ∈ Finset.Iio k, 2 ^ ((k : ℕ) - (i : ℕ)) / 2 * ‖g k‖ := by
          gcongr with i hi; exact hterm i hi
      _ = ‖g k‖ * (1 + (∑ i ∈ Finset.Iio k, (2 : ℝ) ^ ((k : ℕ) - (i : ℕ))) / 2) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      _ ≤ ‖g k‖ * 2 ^ ((k : ℕ) + 1) := by
          gcongr; linarith [pow_pos (two_pos : (0:ℝ) < 2) ((k:ℕ)+1)]
      _ ≤ ‖g k‖ * 2 ^ m := by gcongr; norm_num; omega
      _ = 2 ^ m * ‖g k‖ := by ring
  have hdet : |C.det| = ∏ k, ‖g k‖ := abs_det_eq_prod_gs C hne
  have hCdet : C.det = ((b.det : ℤ) : ℝ) := by
    rw [show C = (Int.castRingHom ℝ).mapMatrix b from rfl, ← RingHom.map_det]; rfl
  rw [← hCdet, ← sq_abs, hdet, ← Finset.prod_pow]
  calc ∏ k, ‖f k‖ ^ 2 ≤ ∏ k, ((2 : ℝ) ^ (2 * m) * ‖g k‖ ^ 2) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro k _
        have := hcol k
        calc ‖f k‖ ^ 2 ≤ (2 ^ m * ‖g k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = _ := by ring
    _ = 2 ^ (2 * m ^ 2) * ∏ k, ‖g k‖ ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]; ring_nf
theorem dual_row {m : ℕ} (C Ci : Matrix (Fin m) (Fin m) ℝ) (h : Ci * C = 1) (i : Fin m) :
    (∑ k, Ci i k ^ 2) * C.det ^ 2 ≤ ∏ l ∈ Finset.univ.erase i, ‖colE C l‖ ^ 2 := by
  set r : Fin m → ℝ := fun k => Ci i k
  set M := C.updateCol i r
  have hinv : C⁻¹ = Ci := Matrix.inv_eq_left_inv h
  have hu : IsUnit C.det := by
    have h1 : Ci.det * C.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
    exact isUnit_iff_ne_zero.2 (fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1)
  have hM : M.det = C.det * ∑ k, Ci i k ^ 2 := by
    have := congrFun (det_smul_inv_mulVec_eq_cramer C r hu) i
    rw [cramer_apply] at this
    rw [← this, hinv]
    simp [Matrix.mulVec, dotProduct, r, sq, Finset.mul_sum]
  have hcolM : ∀ l, ‖colE M l‖ ^ 2 = if l = i then ∑ k, Ci i k ^ 2 else ‖colE C l‖ ^ 2 := by
    intro l
    rw [norm_colE_sq, norm_colE_sq]
    split_ifs with hl
    · subst hl; simp [M, r]
    · simp [M, Matrix.updateCol_ne hl]
  have hH := hadamard_sq M
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hcolM i, if_pos rfl] at hH
  have hrest : ∏ l ∈ Finset.univ.erase i, ‖colE M l‖ ^ 2 = ∏ l ∈ Finset.univ.erase i, ‖colE C l‖ ^ 2 := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [hcolM l, if_neg (Finset.ne_of_mem_erase hl)]
  rw [hrest, hM] at hH
  set s := ∑ k, Ci i k ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hP : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖colE C l‖ ^ 2 :=
    Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  rcases hs.lt_or_eq with hs | hs
  · have : s * (s * C.det ^ 2) ≤ s * ∏ l ∈ Finset.univ.erase i, ‖colE C l‖ ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left this hs
  · rw [← hs, zero_mul]; exact hP
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem getD_map_of {α β : Type} (f : α → β) (d : α) (e : β) (he : f d = e) (l : List α)
    (i : ℕ) : (l.map f).getD i e = f (l.getD i d) := by
  subst he
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl
theorem getD_range_map {α : Type} (m : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < m) :
    ((List.range m).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
theorem ofFn_getD {α : Type} (d : α) (l : List α) (m : ℕ) (h : l.length = m) :
    List.ofFn (fun i : Fin m => l.getD i d) = l := by
  apply List.ext_getElem (by simp [h])
  intro n h1 h2
  simp only [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2
theorem range_map_eq_ofFn {α : Type} (m : ℕ) (f : ℕ → α) :
    (List.range m).map f = List.ofFn (fun i : Fin m => f i) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2; simp
theorem sum_zipWith_mul {α : Type} [CommRing α] : ∀ (m : ℕ) (a b : List α),
    a.length = m → b.length = m →
    (List.zipWith (· * ·) a b).sum = ∑ i : Fin m, a.getD i 0 * b.getD i 0
  | 0, [], [], _, _ => by simp
  | m+1, x :: a, y :: b, ha, hb => by
      simp only [List.length_cons, add_left_inj] at ha hb
      rw [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, sum_zipWith_mul m a b ha hb]
      simp
theorem dotQ_eq' {m : ℕ} (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    dotQ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0 := sum_zipWith_mul m a b ha hb
theorem dotZ_eq' {m : ℕ} (a b : ZV) (ha : a.length = m) (hb : b.length = m) :
    dotZ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0 := sum_zipWith_mul m a b ha hb
theorem sqNormQ_eq {m : ℕ} (a : QV) (ha : a.length = m) :
    sqNormQ a = ∑ i : Fin m, a.getD i 0 ^ 2 := by
  unfold sqNormQ; rw [dotQ_eq' a a ha ha]; simp [sq]
theorem row_length {α : Type} {m : ℕ} {A : List (List α)} (h : IsSqM m A) (i : ℕ) (hi : i < m) :
    (A.getD i []).length = m := by
  apply h.2
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact hi)]
  exact List.getElem_mem _
theorem flatMap_single {α β : Type} (f : α → β) (a : List α) :
    a.flatMap (fun x => [f x]) = a.map f := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [List.flatMap_cons, ih]
theorem castV_eq (a : ZV) : castV a = a.map (fun x : ℤ => (x : ℚ)) := by
  simp [castV, flatMap_single]
theorem getD_castV (a : ZV) (i : ℕ) : (castV a).getD i 0 = ((a.getD i 0 : ℤ) : ℚ) := by
  rw [castV_eq]
  exact getD_map_of (fun x : ℤ => (x : ℚ)) 0 0 Int.cast_zero a i
theorem getD_colZ (A : ZM) (j i : ℕ) : (colZ A j).getD i 0 = (A.getD i []).getD j 0 := by
  unfold colZ; exact getD_map_of (fun r => r.getD j 0) [] 0 (by simp) A i
theorem getD_colQ (A : QM) (j i : ℕ) : (colQ A j).getD i 0 = (A.getD i []).getD j 0 := by
  unfold colQ; exact getD_map_of (fun r => r.getD j 0) [] 0 (by simp) A i
theorem getD_mvQ (A : QM) (v : QV) (i : ℕ) : (mvQ A v).getD i 0 = dotQ (A.getD i []) v := by
  unfold mvQ; exact getD_map_of (fun r => dotQ r v) [] 0 rfl A i
theorem length_castV (a : ZV) : (castV a).length = a.length := by simp [castV_eq]
theorem length_colZ (A : ZM) (j : ℕ) : (colZ A j).length = A.length := by simp [colZ]
theorem length_colQ (A : QM) (j : ℕ) : (colQ A j).length = A.length := by simp [colQ]
theorem length_mvQ (A : QM) (v : QV) : (mvQ A v).length = A.length := by simp [mvQ]
theorem mvQ_getD {m : ℕ} (A : QM) (v : QV) (hA : IsSqM m A) (hv : v.length = m) (i : Fin m) :
    (mvQ A v).getD i 0 = ∑ j : Fin m, toMQ m A i j * v.getD j 0 := by
  rw [getD_mvQ, dotQ_eq' _ _ (row_length hA i i.2) hv]; rfl
theorem toMQ_castM {m : ℕ} (H : ZM) : toMQ m (castM H) = (toMZ m H).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [toMQ, toMZ, Matrix.of_apply, Matrix.map_apply, castM]
  rw [getD_map_of castV [] [] (by simp [castV]), getD_castV]
theorem isSqM_mmQ {m : ℕ} (A C : QM) (hA : A.length = m) : IsSqM m (mmQ m A C) := by
  refine ⟨by simp [mmQ, hA], ?_⟩
  intro r hr
  simp only [mmQ, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp
theorem toMQ_mmQ {m : ℕ} (A C : QM) (hA : IsSqM m A) (hC : C.length = m) :
    toMQ m (mmQ m A C) = toMQ m A * toMQ m C := by
  ext i j
  have e1 : (mmQ m A C).getD i [] = (List.range m).map (fun j => dotQ (A.getD i []) (colQ C j)) := by
    unfold mmQ
    rw [List.getD_eq_getElem _ _ (by simp [hA.1]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [hA.1])]
  simp only [toMQ, Matrix.of_apply, Matrix.mul_apply]
  rw [e1]
  rw [getD_range_map m _ 0 j j.2, dotQ_eq' _ _ (row_length hA i i.2) (by rw [length_colQ, hC])]
  apply Finset.sum_congr rfl
  intro k _
  rw [getD_colQ]
theorem toMQ_trQ {m : ℕ} (A : QM) (hA : IsSqM m A) : toMQ m (trQ m A) = (toMQ m A)ᵀ := by
  ext i j
  simp only [toMQ, Matrix.of_apply, Matrix.transpose_apply, trQ]
  rw [getD_range_map m _ [] i i.2, getD_colQ]
theorem isSqM_trQ {m : ℕ} (A : QM) (hA : A.length = m) : IsSqM m (trQ m A) := by
  refine ⟨by simp [trQ], ?_⟩
  intro r hr
  simp only [trQ, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp [colQ, hA]
theorem ofFn_toMZ {m : ℕ} (A : ZM) (hA : IsSqM m A) :
    List.ofFn (fun a : Fin m => List.ofFn (fun b : Fin m => toMZ m A a b)) = A := by
  conv_rhs => rw [← ofFn_getD [] A m hA.1]
  congr 1; funext a
  exact ofFn_getD 0 _ m (row_length hA a a.2)
theorem ofFn_toMZ' {m : ℕ} (A : ZM) (hA : IsSqM m A) :
    List.ofFn (fun a : Fin m => List.ofFn (toMZ m A a)) = A := ofFn_toMZ A hA
theorem toMZ_ofFn {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    toMZ m (List.ofFn (fun a : Fin m => List.ofFn (fun b : Fin m => M a b))) = M := by
  ext i j
  simp [toMZ, List.getD_eq_getElem]
theorem isSqM_ofFn {m : ℕ} {α : Type} (M : Fin m → Fin m → α) :
    IsSqM m (List.ofFn (fun a : Fin m => List.ofFn (fun b : Fin m => M a b))) := by
  refine ⟨by simp, ?_⟩
  intro r hr
  rw [List.mem_ofFn] at hr
  obtain ⟨a, rfl⟩ := hr
  simp
theorem tauSq_eq {m : ℕ} (S : Sec) (H : ZM) (hm : S.m = m) (hBi : IsSqM m S.Bi)
    (hH : IsSqM m H) :
    tauSq S H = List.ofFn (fun j : Fin m =>
      ∑ i : Fin m, ((toMQ m S.Bi * (toMZ m H).map (Int.cast : ℤ → ℚ)) i j) ^ 2) := by
  unfold tauSq
  rw [hm, range_map_eq_ofFn]
  congr 1; funext j
  rw [sqNormQ_eq _ (by rw [length_mvQ, hBi.1])]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvQ_getD _ _ hBi (by rw [length_castV, length_colZ, hH.1])]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  congr 2
  funext k
  rw [getD_castV, getD_colZ]; rfl
theorem prod_ofFn' {m : ℕ} (f : Fin m → ℚ) : (List.ofFn f).prod = ∏ j, f j := List.prod_ofFn
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem num_cast_of_dvd (x : ℚ) (N : ℕ) (h : x.den ∣ N) : (((x * N).num : ℤ) : ℚ) = x * N := by
  obtain ⟨k, hk⟩ := h
  have : x * (N : ℚ) = ((x.num * k : ℤ) : ℚ) := by
    rw [hk]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [this, Rat.num_intCast]
theorem denProd_pos (A : QM) : 0 < denProd A := by
  unfold denProd
  apply List.prod_pos
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.den_pos
theorem den_dvd_denProd (A : QM) (x : ℚ) (r : QV) (hr : r ∈ A) (hx : x ∈ r) :
    x.den ∣ denProd A := by
  unfold denProd
  apply List.dvd_prod
  exact List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨r, hr, hx⟩, rfl⟩
theorem getD_mem {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
theorem latInt_entry {m : ℕ} (Bi : QM) (hBi : IsSqM m Bi) (i j : Fin m) :
    ((toMZ m (latInt Bi) i j : ℤ) : ℚ) = (denProd Bi : ℚ) * toMQ m Bi i j := by
  simp only [toMZ, toMQ, Matrix.of_apply, latInt]
  rw [getD_map_of (fun r => r.map (fun x => (x * (denProd Bi : ℚ)).num)) [] [] rfl,
      getD_map_of (fun x => (x * (denProd Bi : ℚ)).num) 0 0 (by simp)]
  rw [num_cast_of_dvd _ _ (den_dvd_denProd Bi _ _ (getD_mem _ _ _ (by rw [hBi.1]; exact i.2))
    (getD_mem _ _ _ (by rw [row_length hBi i i.2]; exact j.2)))]
  ring
theorem isSqM_latInt {m : ℕ} (Bi : QM) (hBi : IsSqM m Bi) : IsSqM m (latInt Bi) := by
  refine ⟨by simp [latInt, hBi.1], ?_⟩
  intro r hr
  simp only [latInt, List.mem_map] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  simp [hBi.2 r0 h0]
theorem latInt_map {m : ℕ} (Bi : QM) (hBi : IsSqM m Bi) :
    (toMZ m (latInt Bi)).map (Int.cast : ℤ → ℚ) = (denProd Bi : ℚ) • toMQ m Bi := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact latInt_entry Bi hBi i j
theorem exists_mul_eq {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℤ)
    (h : InfoLossLAR.WorstCase.lattice P ⊆ InfoLossLAR.WorstCase.lattice Q) :
    ∃ U, P = Q * U := by
  have hk : ∀ k : Fin m, ∃ z : Fin m → ℤ, Q *ᵥ z = fun i => P i k := by
    intro k
    obtain ⟨z, hz⟩ := h ⟨Pi.single k 1, rfl⟩
    refine ⟨z, ?_⟩
    have := congrArg WithLp.ofLp hz
    funext i
    have hi := congrFun this i
    simp only [InfoLossLAR.WorstCase.latVec, WithLp.ofLp_toLp, Matrix.mulVec_single_one,
      Matrix.col_apply] at hi
    exact_mod_cast hi
  choose z hz using hk
  refine ⟨Matrix.of fun i k => z k i, ?_⟩
  ext i k
  rw [Matrix.mul_apply]
  have := congrFun (hz k) i
  rw [← this]; simp [Matrix.mulVec, dotProduct]
theorem map_cast_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℤ) :
    (M * N).map (Int.cast : ℤ → ℚ) = M.map (Int.cast : ℤ → ℚ) * N.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem det_map_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = ((M.det : ℤ) : ℚ) := by
  rw [show M.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl, ← RingHom.map_det]
  rfl
theorem val_succAbove {k : ℕ} (j : Fin (k + 1)) (a : Fin k) :
    ((j.succAbove a : Fin (k + 1)) : ℕ) = if (a : ℕ) < j then (a : ℕ) else (a : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
theorem eraseAt_eq_ofFn {α : Type} (d : α) {k : ℕ} (l : List α) (hl : l.length = k + 1)
    (j : Fin (k + 1)) :
    eraseAt l j = List.ofFn (fun a : Fin k => l.getD (j.succAbove a) d) := by
  have hj := j.2
  apply List.ext_getElem
  · simp only [eraseAt, List.length_append, List.length_take, List.length_drop, hl,
      List.length_ofFn]; omega
  · intro t h1 h2
    simp only [List.getElem_ofFn]
    have ht : t < k := by simpa using h2
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact (j.succAbove ⟨t, ht⟩).2)]
    simp only [eraseAt, List.getElem_append, List.length_take, hl]
    have hv := val_succAbove j ⟨t, ht⟩
    simp only at hv
    split_ifs with h
    · rw [List.getElem_take]; congr 1; rw [hv, if_pos (by omega)]
    · rw [List.getElem_drop]; congr 1; rw [hv, if_neg (by omega)]; omega
theorem minorZ_eq {k : ℕ} (H : ZM) (hH : IsSqM (k + 1) H) (j i : Fin (k + 1)) :
    minorZ H j i = List.ofFn (fun a : Fin k => List.ofFn
      (((toMZ (k + 1) H).submatrix j.succAbove i.succAbove) a)) := by
  unfold minorZ
  rw [eraseAt_eq_ofFn [] H hH.1 j, List.map_ofFn]
  congr 1; funext a
  simp only [Function.comp]
  rw [eraseAt_eq_ofFn 0 _ (row_length hH _ (j.succAbove a).2) i]
  rfl
theorem sign_eq (a b : ℕ) : (if (a + b) % 2 = 0 then (1 : ℤ) else -1) = (-1) ^ (b + a) := by
  rw [neg_one_pow_eq_ite, add_comm b a]
  simp [Nat.even_iff]
theorem detL_eq {m : ℕ} (detL : ZM → ℤ) (hD : DetSpec detL) (H : ZM) (hH : IsSqM m H) :
    detL H = (toMZ m H).det := by
  have := hD m (toMZ m H)
  rwa [ofFn_toMZ' H hH] at this
theorem toMZ_hiOf {m : ℕ} (hm : 0 < m) (detL : ZM → ℤ) (hD : DetSpec detL) (H : ZM)
    (hH : IsSqM m H) :
    toMZ m (hiOf detL m H) = (toMZ m H).det • adjugate (toMZ m H) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, adjugate_fin_succ_eq_det_submatrix]
  show ((hiOf detL (k + 1) H).getD i []).getD j 0 = _
  unfold hiOf
  rw [getD_map_of (fun r => r.map (detL H * ·)) [] [] rfl,
    getD_map_of (detL H * ·) 0 0 (by simp), detL_eq detL hD H hH]
  unfold adjZ
  rw [getD_range_map _ _ [] i i.2, getD_range_map _ _ 0 j j.2, minorZ_eq H hH j i,
    hD k, sign_eq]
theorem isSqM_hiOf {m : ℕ} (detL : ZM → ℤ) (H : ZM) : IsSqM m (hiOf detL m H) := by
  refine ⟨by simp [hiOf, adjZ], ?_⟩
  intro r hr
  simp only [hiOf, adjZ, List.mem_map] at hr
  obtain ⟨r0, ⟨i, _, rfl⟩, rfl⟩ := hr
  simp
theorem lll_unimod' {n : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll) (hD : DetSpec detL)
    (S : Sec) (hS : WF n S) (hm : 0 < S.m) :
    IsSqM S.m (basisH lll S) ∧ IsSqM S.m (hiOf detL S.m (basisH lll S)) ∧
    toMZ S.m (basisH lll S) * toMZ S.m (hiOf detL S.m (basisH lll S)) = 1 ∧
    ∃ A : Matrix (Fin S.m) (Fin S.m) ℤ, A.det ≠ 0 ∧ ∃ D : ℚ, 0 < D ∧
      toMQ S.m S.Bi * (toMZ S.m (basisH lll S)).map (Int.cast) =
        D⁻¹ • (InfoLossLAR.WorstCase.NativeLLL.basis A).map (Int.cast) := by
  obtain ⟨_, _, _, _, hB, hBi, hBBi⟩ := hS
  set m := S.m with hmdef
  set Dn := denProd S.Bi with hDndef
  have hDn : (0 : ℚ) < Dn := by exact_mod_cast denProd_pos S.Bi
  set A := toMZ m (latInt S.Bi) with hAdef
  have hAq : A.map (Int.cast : ℤ → ℚ) = (Dn : ℚ) • toMQ m S.Bi := latInt_map S.Bi hBi
  have hdetBi : (toMQ m S.Bi).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hBBi
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hAdet : A.det ≠ 0 := by
    intro h0
    have := det_map_cast A
    rw [hAq, Matrix.det_smul, h0, Int.cast_zero, Fintype.card_fin] at this
    exact (mul_ne_zero (pow_ne_zero _ hDn.ne') hdetBi) this
  have hlat : latInt S.Bi = InfoLossLAR.WorstCase.RationalInverse.Native.inputRows A :=
    (ofFn_toMZ _ (isSqM_latInt S.Bi hBi)).symm
  have hLout : lll (latInt S.Bi) = List.ofFn (fun a : Fin m => List.ofFn (fun b : Fin m =>
      InfoLossLAR.WorstCase.NativeLLL.basis A a b)) := by
    rw [hlat, hL A hAdet]; rfl
  have hle := InfoLossLAR.WorstCase.NativeLLL.basis_lattice_eq A
  obtain ⟨U, hU⟩ := exists_mul_eq (InfoLossLAR.WorstCase.NativeLLL.basis A) A hle.subset
  obtain ⟨V, hV⟩ := exists_mul_eq A (InfoLossLAR.WorstCase.NativeLLL.basis A) hle.symm.subset
  have hUV : U * V = 1 := by
    have h1 : A * (U * V) = A * 1 := by rw [mul_one, ← Matrix.mul_assoc, ← hU, ← hV]
    have h2 : (A.adjugate * A) * (U * V) = (A.adjugate * A) * 1 := by
      rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
    rw [Matrix.adjugate_mul] at h2
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul] at this
    exact mul_left_cancel₀ hAdet this
  have hdU : U.det = 1 ∨ U.det = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [← Matrix.det_mul, hUV, Matrix.det_one])
  have hbA : (InfoLossLAR.WorstCase.NativeLLL.basis A).map (Int.cast : ℤ → ℚ) =
      (Dn : ℚ) • (toMQ m S.Bi * U.map (Int.cast : ℤ → ℚ)) := by
    rw [hU, map_cast_mul, hAq, Matrix.smul_mul]
  have hLsq : IsSqM m (lll (latInt S.Bi)) := by rw [hLout]; exact isSqM_ofFn _
  have hmm : toMQ m (mmQ m S.B (castM (lll (latInt S.Bi)))) =
      (Dn : ℚ) • U.map (Int.cast : ℤ → ℚ) := by
    rw [toMQ_mmQ _ _ hB (by simp [castM, hLsq.1]), toMQ_castM, hLout, toMZ_ofFn, hbA,
      Matrix.mul_smul, ← Matrix.mul_assoc, hBBi, Matrix.one_mul]
  set H := basisH lll S with hHdef
  have hHU : toMZ m H = U := by
    ext i j
    simp only [toMZ, Matrix.of_apply, H, basisH]
    rw [getD_map_of (fun r => r.map (fun x => (x / (Dn : ℚ)).num)) [] [] rfl,
        getD_map_of (fun x => (x / (Dn : ℚ)).num) 0 0 (by simp)]
    have := congrFun (congrFun hmm i) j
    simp only [toMQ, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hDn.ne', Rat.num_intCast]
  have hHsq : IsSqM m H := by
    have h0 := isSqM_mmQ (m := m) S.B (castM (lll (latInt S.Bi))) hB.1
    refine ⟨by simp only [H, basisH, List.length_map]; exact h0.1, ?_⟩
    intro r hr
    simp only [H, basisH, List.mem_map] at hr
    obtain ⟨r0, h1, rfl⟩ := hr
    simp [h0.2 r0 h1]
  refine ⟨hHsq, isSqM_hiOf detL H, ?_, A, hAdet, Dn, hDn, ?_⟩
  · rw [toMZ_hiOf hm detL hD H hHsq, hHU, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hdU with h | h <;> rw [h] <;> norm_num
  · rw [hHU, hbA, smul_smul, inv_mul_cancel₀ hDn.ne', one_smul]
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV
theorem m_lt_two_pow (m : ℕ) : m < 2 ^ m := Nat.lt_two_pow_self
theorem exp_bound (m n : ℕ) (hmn : m ≤ n) (a : ℕ) (ha : a ≤ 64) :
    a * m ^ 3 ≤ 2 ^ (4 * n + 16) := by
  have h1 : m ^ 3 ≤ 2 ^ (3 * m) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (m_lt_two_pow m).le 3
  have h2 : 2 ^ (3 * m) ≤ 2 ^ (4 * n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc a * m ^ 3 ≤ 64 * 2 ^ (4 * n + 10) := Nat.mul_le_mul ha (h1.trans h2)
    _ = 2 ^ (4 * n + 16) := by rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; ring
theorem need_facts' {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (2 * Ym m + 1) ^ m ≤ convNeed n ∧ Kb m ≤ convNeed n := by
  have hfac : m.factorial ≤ 2 ^ (m * m) := by
    calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
      _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (m_lt_two_pow m).le m
      _ = 2 ^ (m * m) := by rw [← pow_mul]
  have hm3 : m ^ 3 ≤ 2 ^ (3 * m) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (m_lt_two_pow m).le 3
  have hY : 2 * Ym m + 1 ≤ 2 ^ (2 * (m * m) + 3 * m + 20) := by
    unfold Ym
    have : m.factorial * 2 ^ (m * m) * 2 ^ 17 * m ^ 3 ≤
        2 ^ (m * m) * 2 ^ (m * m) * 2 ^ 17 * 2 ^ (3 * m) := by
      gcongr
    have h2 : 2 ^ (m * m) * 2 ^ (m * m) * 2 ^ 17 * 2 ^ (3 * m) =
        2 ^ (2 * (m * m) + 3 * m + 17) := by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    have h3 : 2 ^ (2 * (m * m) + 3 * m + 20) = 8 * 2 ^ (2 * (m * m) + 3 * m + 17) := by
      rw [show 2 * (m * m) + 3 * m + 20 = 3 + (2 * (m * m) + 3 * m + 17) by ring, pow_add]; norm_num
    have h4 : 1 ≤ 2 ^ (2 * (m * m) + 3 * m + 17) := Nat.one_le_two_pow
    omega
  have hm1 : 1 ≤ m := hm
  have hexp1 : m * (2 * (m * m) + 3 * m + 20) ≤ 2 ^ (4 * n + 16) := by
    have : m * (2 * (m * m) + 3 * m + 20) ≤ 25 * m ^ 3 := by
      have hmm : m ≤ m * m := Nat.le_mul_of_pos_left m hm
      have : m * m ≤ m ^ 3 := by rw [← sq]; exact Nat.pow_le_pow_right hm (by norm_num)
      nlinarith
    exact this.trans (exp_bound m n hmn 25 (by norm_num))
  have hexp2 : 2 * m ^ 2 + 16 * m + 46 ≤ 2 ^ (4 * n + 16) := by
    have : 2 * m ^ 2 + 16 * m + 46 ≤ 64 * m ^ 3 := by
      have hmm : m ≤ m * m := Nat.le_mul_of_pos_left m hm
      have : m * m ≤ m ^ 3 := by rw [← sq]; exact Nat.pow_le_pow_right hm (by norm_num)
      nlinarith
    exact this.trans (exp_bound m n hmn 64 (by norm_num))
  unfold convNeed
  constructor
  · calc (2 * Ym m + 1) ^ m ≤ (2 ^ (2 * (m * m) + 3 * m + 20)) ^ m := Nat.pow_le_pow_left hY m
      _ = 2 ^ (m * (2 * (m * m) + 3 * m + 20)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ (4 * n + 16)) := Nat.pow_le_pow_right (by norm_num) hexp1
  · unfold Kb
    have h16 : m ^ 16 ≤ 2 ^ (16 * m) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (m_lt_two_pow m).le 16
    have : 2 ^ (2 * m ^ 2 + 45) * m ^ 16 ≤ 2 ^ (2 * m ^ 2 + 45) * 2 ^ (16 * m) :=
      Nat.mul_le_mul_left _ h16
    have h5 : 2 ^ (2 * m ^ 2 + 45) * 2 ^ (16 * m) + 6 ≤ 2 ^ (2 * m ^ 2 + 16 * m + 46) := by
      have e1 : 2 ^ (2 * m ^ 2 + 45) * 2 ^ (16 * m) = 2 ^ (2 * m ^ 2 + 45 + 16 * m) :=
        (pow_add _ _ _).symm
      have e2 : 2 ^ (2 * m ^ 2 + 16 * m + 46) = 2 * 2 ^ (2 * m ^ 2 + 45 + 16 * m) := by
        rw [← pow_succ']; congr 1; ring
      rw [e1, e2]
      have : 8 ≤ 2 ^ (2 * m ^ 2 + 45 + 16 * m) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc 2 ^ (2 * m ^ 2 + 45) * m ^ 16 + 6 ≤ 2 ^ (2 * m ^ 2 + 16 * m + 46) := by omega
      _ ≤ 2 ^ (2 ^ (4 * n + 16)) := Nat.pow_le_pow_right (by norm_num) hexp2
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem det_sq_of_inv {m : ℕ} (H Hi : Matrix (Fin m) (Fin m) ℤ) (h : H * Hi = 1) :
    ((H.det : ℤ) : ℚ) ^ 2 = 1 := by
  have : H.det * Hi.det = 1 := by rw [← det_mul, h, det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1 <;> rw [h1] <;> norm_num
theorem colsq_prod_le {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.det ≠ 0) :
    ∏ j, ∑ i, ((InfoLossLAR.WorstCase.NativeLLL.basis A i j : ℤ) : ℚ) ^ 2 ≤
      2 ^ (2 * m ^ 2) * (((InfoLossLAR.WorstCase.NativeLLL.basis A).det : ℤ) : ℚ) ^ 2 := by
  have h := lll_defect hm A hA
  simp only [norm_colE_sq, Matrix.map_apply] at h
  exact_mod_cast h
theorem tau_defect' {n : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll) (hD : DetSpec detL)
    (S : Sec) (hS : WF n S) (hm : 0 < S.m) :
    (tauSq S (basisH lll S)).prod ≤ 2 ^ (2 * S.m ^ 2) * (toMQ S.m S.Bi).det ^ 2 := by
  obtain ⟨hHsq, _, hinv, A, hAdet, D, hD0, hrel⟩ := lll_unimod' lll detL hL hD S hS hm
  have hBi := hS.2.2.2.2.2.1
  set H := basisH lll S
  set N := InfoLossLAR.WorstCase.NativeLLL.basis A
  rw [tauSq_eq S H rfl hBi hHsq, prod_ofFn', hrel]
  have e1 : ∀ j, ∑ i, ((D⁻¹ • N.map (Int.cast : ℤ → ℚ)) i j) ^ 2 =
      (D⁻¹) ^ 2 * ∑ i, ((N i j : ℤ) : ℚ) ^ 2 := by
    intro j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp [Matrix.smul_apply, mul_pow]
  rw [Finset.prod_congr rfl (fun j _ => e1 j)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet : (toMQ S.m S.Bi).det ^ 2 = (D⁻¹) ^ (2 * S.m) * ((N.det : ℤ) : ℚ) ^ 2 := by
    have := congrArg Matrix.det hrel
    rw [det_mul, det_smul, det_map_cast, det_map_cast, Fintype.card_fin] at this
    have h2 := det_sq_of_inv _ _ hinv
    calc (toMQ S.m S.Bi).det ^ 2 = ((toMQ S.m S.Bi).det * (((toMZ S.m H).det : ℤ) : ℚ)) ^ 2 := by
          rw [mul_pow, h2, mul_one]
      _ = _ := by rw [this, mul_pow, ← pow_mul, mul_comm S.m 2]
  rw [hdet]
  have := colsq_prod_le hm A hAdet
  have hp : 0 ≤ ((D⁻¹) ^ 2) ^ S.m := by positivity
  calc ((D⁻¹) ^ 2) ^ S.m * ∏ j, ∑ i, ((N i j : ℤ) : ℚ) ^ 2
      ≤ ((D⁻¹) ^ 2) ^ S.m * (2 ^ (2 * S.m ^ 2) * ((N.det : ℤ) : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left this hp
    _ = _ := by rw [← pow_mul]; ring
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem dual_row_Q {m : ℕ} (C Ci : Matrix (Fin m) (Fin m) ℚ) (h : Ci * C = 1) (i : Fin m) :
    (∑ k, Ci i k ^ 2) * C.det ^ 2 ≤ ∏ l ∈ Finset.univ.erase i, ∑ k, C k l ^ 2 := by
  have hmul : (Ci * C).map (Rat.cast : ℚ → ℝ) = Ci.map (Rat.cast : ℚ → ℝ) * C.map (Rat.cast : ℚ → ℝ) :=
    Matrix.map_mul (f := Rat.castHom ℝ)
  have h' : Ci.map (Rat.cast : ℚ → ℝ) * C.map (Rat.cast : ℚ → ℝ) = 1 := by
    rw [← hmul, h]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have hdet : (C.map (Rat.cast : ℚ → ℝ)).det = ((C.det : ℚ) : ℝ) := by
    rw [show C.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix C from rfl, ← RingHom.map_det]
    rfl
  have := dual_row _ _ h' i
  simp only [norm_colE_sq, Matrix.map_apply] at this
  rw [hdet] at this
  exact_mod_cast this
theorem foldl_max_spec : ∀ (ps : List (ℚ × ℕ)) (init : ℚ × ℕ),
    ((ps.foldl (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) init) = init ∨
      ps.foldl (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) init ∈ ps) ∧
    init.1 ≤ (ps.foldl (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) init).1 ∧
    ∀ p ∈ ps, p.1 ≤ (ps.foldl (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) init).1
  | [], init => by simp
  | p :: ps, init => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec ps (if init.1 < p.1 then p else init)
    have hi' : init.1 ≤ (if init.1 < p.1 then p else init).1 ∧
        p.1 ≤ (if init.1 < p.1 then p else init).1 ∧
        ((if init.1 < p.1 then p else init) = init ∨ (if init.1 < p.1 then p else init) = p) := by
      split_ifs with h
      · exact ⟨h.le, le_rfl, Or.inr rfl⟩
      · exact ⟨le_rfl, not_lt.1 h, Or.inl rfl⟩
    refine ⟨?_, hi'.1.trans h2, ?_⟩
    · rcases h1 with h | h
      · rcases hi'.2.2 with h' | h'
        · left; rw [h, h']
        · right; rw [h, h']; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hi'.2.1.trans h2
      · exact h3 q hq
theorem argmaxQ_spec (l : QV) (hl : l ≠ []) :
    argmaxQ l < l.length ∧ ∀ x ∈ l, x ≤ l.getD (argmaxQ l) 0 := by
  unfold argmaxQ
  obtain ⟨h1, -, h3⟩ := foldl_max_spec (l.zip (List.range l.length)) (l.headD 0, 0)
  have hr : ((l.zip (List.range l.length)).foldl
      (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) (l.headD 0, 0)).2 < l.length ∧
      l.getD ((l.zip (List.range l.length)).foldl
        (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) (l.headD 0, 0)).2 0 =
      ((l.zip (List.range l.length)).foldl
        (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) (l.headD 0, 0)).1 := by
    rcases h1 with h | h
    · rw [h]; obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl; simp
    · obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem h
      rw [← hkr]
      simp only [List.length_zip, List.length_range, min_self] at hk
      simp [List.getElem_zip, List.getElem_range, hk, List.getD_eq_getElem]
  refine ⟨hr.1, fun x hx => ?_⟩
  rw [hr.2]
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  apply h3 (l[k], k)
  have : (l.zip (List.range l.length))[k]'(by simp [hk]) = (l[k], k) := by simp
  rw [← this]; exact List.getElem_mem _
theorem branch_count' {n : ℕ} (S : Sec) (H Hi : ZM) (hS : WF n S) (hm : 0 < S.m)
    (hH : IsSqM S.m H) (hHi : IsSqM S.m Hi) (hinv : toMZ S.m H * toMZ S.m Hi = 1)
    (hdef : (tauSq S H).prod ≤ 2 ^ (2 * S.m ^ 2) * (toMQ S.m S.Bi).det ^ 2)
    (hthin : isThin S H = true) :
    (2 * brW S Hi (argmaxQ (tauSq S H)) + 2).toNat ≤ Kb S.m := by
  obtain ⟨_, _, _, _, hB, hBi, hBBi⟩ := hS
  set Bq := toMQ S.m S.B with hBq
  set Biq := toMQ S.m S.Bi with hBiq
  set Hq := (toMZ S.m H).map (Int.cast : ℤ → ℚ) with hHq
  set Hiq := (toMZ S.m Hi).map (Int.cast : ℤ → ℚ) with hHiq
  set C := Biq * Hq with hC
  set Ci := Hiq * Bq with hCi
  have hHH : Hiq * Hq = 1 := by
    have : toMZ S.m Hi * toMZ S.m H = 1 := mul_eq_one_comm.1 hinv
    rw [hHiq, hHq, ← map_cast_mul, this]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have hCiC : Ci * C = 1 := by
    rw [hCi, hC, Matrix.mul_assoc, ← Matrix.mul_assoc Bq, hBBi, Matrix.one_mul, hHH]
  have htau := tauSq_eq S H rfl hBi hH
  have hlen : (tauSq S H).length = S.m := by rw [htau]; simp
  have hne : tauSq S H ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨hi0, hmax⟩ := argmaxQ_spec (tauSq S H) hne
  rw [hlen] at hi0
  set i0 := argmaxQ (tauSq S H) with hi0def
  set τ : Fin S.m → ℚ := fun j => ∑ i, (C i j) ^ 2 with hτ
  have hget : ∀ j : Fin S.m, (tauSq S H).getD j 0 = τ j := by
    intro j; rw [htau, List.getD_eq_getElem _ _ (by simp)]; simp [τ, C]
  let I0 : Fin S.m := ⟨i0, hi0⟩
  have hgetI0 : (tauSq S H).getD i0 0 = τ I0 := hget I0
  have hsig : sigSq S.m < τ I0 := by
    unfold isThin at hthin
    rw [List.any_eq_true] at hthin
    obtain ⟨x, hx, hx2⟩ := hthin
    have := hmax x hx
    rw [hgetI0] at this
    simp only [decide_eq_true_eq] at hx2
    linarith
  have hsig0 : 0 < sigSq S.m := by unfold sigSq; positivity
  set s := sqNormQ (mvQ (trQ S.m S.B) (castV (Hi.getD i0 []))) with hsdef
  have htr := isSqM_trQ S.B hB.1
  have hs : s = ∑ k, Ci I0 k ^ 2 := by
    rw [hsdef, sqNormQ_eq _ (by rw [length_mvQ, htr.1])]
    apply Finset.sum_congr rfl; intro k _
    rw [mvQ_getD _ _ htr (by rw [length_castV, row_length hHi i0 hi0]), toMQ_trQ _ hB]
    congr 1
    simp only [hCi, Matrix.mul_apply, Matrix.transpose_apply, hHiq, Matrix.map_apply, getD_castV]
    apply Finset.sum_congr rfl; intro j _; rw [mul_comm]; rfl
  have hdr := dual_row_Q C Ci hCiC I0
  rw [← hs] at hdr
  have hdetC : C.det ^ 2 = Biq.det ^ 2 := by
    rw [hC, det_mul, mul_pow, hHq, det_map_cast, det_sq_of_inv _ _ hinv, mul_one]
  rw [hdetC] at hdr
  have hprod : (tauSq S H).prod = τ I0 * ∏ l ∈ Finset.univ.erase I0, τ l := by
    rw [htau, prod_ofFn', Finset.mul_prod_erase _ _ (Finset.mem_univ I0)]
  rw [hprod] at hdef
  have hdBi : 0 < Biq.det ^ 2 := by
    have : Biq.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hBBi
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hτ0 : 0 < τ I0 := hsig0.trans hsig
  have hP : s * Biq.det ^ 2 * τ I0 ≤ 2 ^ (2 * S.m ^ 2) * Biq.det ^ 2 := by
    calc s * Biq.det ^ 2 * τ I0 ≤ (∏ l ∈ Finset.univ.erase I0, τ l) * τ I0 :=
          mul_le_mul_of_nonneg_right hdr hτ0.le
      _ = τ I0 * ∏ l ∈ Finset.univ.erase I0, τ l := by ring
      _ ≤ _ := hdef
  have hP2 : s * τ I0 ≤ 2 ^ (2 * S.m ^ 2) := by
    have : (s * τ I0) * Biq.det ^ 2 ≤ 2 ^ (2 * S.m ^ 2) * Biq.det ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hdBi
  have hP3 : s * sigSq S.m ≤ 2 ^ (2 * S.m ^ 2) :=
    (mul_le_mul_of_nonneg_left hsig.le hs0).trans hP2
  have hmq : (1 : ℚ) ≤ S.m := by exact_mod_cast hm
  have hbound : s ≤ 2 ^ (2 * S.m ^ 2) * 2 ^ 44 * (S.m : ℚ) ^ 8 := by
    unfold sigSq at hP3
    have hpos : (0 : ℚ) < ((2 : ℚ) ^ 22 * (S.m : ℚ) ^ 4) ^ 2 := by positivity
    rw [mul_one_div, div_le_iff₀ hpos] at hP3
    calc s ≤ 2 ^ (2 * S.m ^ 2) * ((2 : ℚ) ^ 22 * (S.m : ℚ) ^ 4) ^ 2 := hP3
      _ = _ := by ring
  have hfl : (⌊s⌋ : ℚ) ≤ 2 ^ (2 * S.m ^ 2) * 2 ^ 44 * (S.m : ℚ) ^ 8 :=
    (Int.floor_le s).trans hbound
  have hm816 : (S.m : ℚ) ^ 8 ≤ (S.m : ℚ) ^ 16 := pow_le_pow_right₀ hmq (by norm_num)
  have key : ((2 * brW S Hi i0 + 2 : ℤ) : ℚ) ≤ ((Kb S.m : ℕ) : ℚ) := by
    unfold brW Kb
    rw [← hsdef]
    push_cast
    rw [pow_add]
    have h2 : (0 : ℚ) ≤ 2 ^ (2 * S.m ^ 2) * 2 ^ 45 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm816 h2]
  have key' : 2 * brW S Hi i0 + 2 ≤ ((Kb S.m : ℕ) : ℤ) := by exact_mod_cast key
  exact Int.toNat_le.2 key'
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem sum_map_eq {α β : Type} [AddCommMonoid β] {m : ℕ} (f : α → β) (d : α) (r : List α)
    (h : r.length = m) : (r.map f).sum = ∑ p : Fin m, f (r.getD p d) := by
  conv_lhs => rw [← ofFn_getD d r m h]
  rw [List.map_ofFn, List.sum_ofFn]; rfl
theorem children_eq (n P : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) :
    children n P S H Hi i0 = (List.range (min (2 * brW S Hi i0 + 2).toNat P)).map
      (fun k : ℕ => child n S H Hi i0
        (⌊dotQ (castV (Hi.getD i0 [])) S.c⌋ - brW S Hi i0 + ((k : ℕ) : ℤ))) := by
  unfold children
  simp [flatMap_single, List.map_map]
theorem length_combZ (n : ℕ) (Mc : ZM) (y : ZV) : (combZ n Mc y).length = n := by simp [combZ]
theorem getD_combZ {m : ℕ} (n : ℕ) (Mc : ZM) (y : ZV) (hMc : Mc.length = m) (hy : y.length = m)
    (t : ℕ) (ht : t < n) :
    (combZ n Mc y).getD t 0 = ∑ l : Fin m, (Mc.getD l []).getD t 0 * y.getD l 0 := by
  unfold combZ
  rw [getD_range_map _ _ 0 t ht, dotZ_eq' _ _ (by simp [hMc]) hy]
  apply Finset.sum_congr rfl; intro l _
  rw [getD_map_of (fun col : List ℤ => col.getD t 0) [] (0 : ℤ) (by simp) Mc l]
theorem getD_vaddZ (a b : ZV) (t : ℕ) (ha : t < a.length) (hb : t < b.length) :
    (vaddZ a b).getD t 0 = a.getD t 0 + b.getD t 0 := by
  unfold vaddZ
  rw [List.getD_eq_getElem _ _ (by simp [ha, hb]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
theorem length_vaddZ (a b : ZV) : (vaddZ a b).length = min a.length b.length := by
  simp [vaddZ]
theorem getD_vsubQ (a b : QV) (t : ℕ) (ha : t < a.length) (hb : t < b.length) :
    (vsubQ a b).getD t 0 = a.getD t 0 - b.getD t 0 := by
  unfold vsubQ
  rw [List.getD_eq_getElem _ _ (by simp [ha, hb]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
theorem length_vsubQ (a b : QV) : (vsubQ a b).length = min a.length b.length := by
  simp [vsubQ]
theorem getD_smulZ (α : ℤ) (a : ZV) (t : ℕ) : (smulZ α a).getD t 0 = α * a.getD t 0 :=
  getD_map_of (fun x => α * x) 0 0 (by simp) a t
theorem length_smulZ (α : ℤ) (a : ZV) : (smulZ α a).length = a.length := by simp [smulZ]
theorem isSqM_idQ (k : ℕ) (a : ℚ) : IsSqM k (idQ k a) := by
  refine ⟨by simp [idQ], ?_⟩
  intro r hr
  simp only [idQ, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp
theorem toMQ_idQ (k : ℕ) (a : ℚ) : toMQ k (idQ k a) = a • (1 : Matrix (Fin k) (Fin k) ℚ) := by
  ext i j
  simp only [toMQ, Matrix.of_apply, idQ, Matrix.smul_apply, smul_eq_mul]
  rw [getD_range_map _ _ [] i i.2, getD_range_map _ _ 0 j j.2]
  by_cases h : i = j
  · subst h; simp
  · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [this, h]
theorem rnd_close (x : ℚ) : |x - (rnd x : ℚ)| ≤ 1 / 2 := by
  unfold rnd
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]; constructor <;> linarith
theorem sum_sq_le_sq_sum {k : ℕ} (d : Fin k → ℚ) : ∑ a, d a ^ 2 ≤ (∑ a, |d a|) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum; intro a _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun b => |d b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    (abs_nonneg _)
end FourBlockIP350.CV.LB
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
theorem length_eraseAt {α : Type} (l : List α) (k i0 : ℕ) (hl : l.length = k + 1) (hi0 : i0 < k + 1) :
    (eraseAt l i0).length = k := by
  have := eraseAt_eq_ofFn (l[0]'(by rw [hl]; omega)) l hl ⟨i0, hi0⟩
  simp only at this
  rw [this, List.length_ofFn]
theorem mem_of_mem_eraseAt {α : Type} (l : List α) (i0 : ℕ) (x : α) (h : x ∈ eraseAt l i0) : x ∈ l := by
  unfold eraseAt at h
  rcases List.mem_append.1 h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h
theorem isSqM_castM {m : ℕ} (A : ZM) (hA : IsSqM m A) : IsSqM m (castM A) := by
  refine ⟨by simp [castM, hA.1], ?_⟩
  intro r hr
  simp only [castM, List.mem_map] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  rw [length_castV]; exact hA.2 r0 h0
theorem list_ext_getD {α : Type} (d : α) (a b : List α) (n : ℕ) (ha : a.length = n) (hb : b.length = n)
    (h : ∀ t < n, a.getD t d = b.getD t d) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro t h1 h2
  have := h t (by rw [← ha]; exact h1)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
end FourBlockIP350.CV.LB
end
section
namespace FourBlockIP350.CV.LB
open FourBlockIP350.CV Matrix
open scoped BigOperators
theorem getD_ofFn' {α : Type} {k : ℕ} (f : Fin k → α) (d : α) (a : Fin k) :
    (List.ofFn f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem getD_mvQ_idQ {k : ℕ} (r : ℚ) (v : QV) (hv : v.length = k) (a : Fin k) :
    (mvQ (idQ k r) v).getD a 0 = r * v.getD a 0 := by
  rw [mvQ_getD _ _ (isSqM_idQ k _) hv, toMQ_idQ]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem sumAbs_eraseAt_mmQ {k : ℕ} (Hi : ZM) (B : QM) (i0 : ℕ) (hi0 : i0 < k + 1)
    (hHi : IsSqM (k + 1) Hi) (hB : IsSqM (k + 1) B) :
    sumAbsQ (eraseAt (mmQ (k + 1) (castM Hi) B) i0).flatten =
      ∑ a : Fin k, ∑ p, |((toMZ (k + 1) Hi).map (Int.cast : ℤ → ℚ) * toMQ (k + 1) B)
        ((⟨i0, hi0⟩ : Fin (k + 1)).succAbove a) p| := by
  have hmmsq := isSqM_mmQ (m := k + 1) (castM Hi) B (by simp [castM, hHi.1])
  have hGm : toMQ (k + 1) (mmQ (k + 1) (castM Hi) B) =
      (toMZ (k + 1) Hi).map (Int.cast : ℤ → ℚ) * toMQ (k + 1) B := by
    rw [toMQ_mmQ _ _ (isSqM_castM Hi hHi) hB.1, toMQ_castM]
  rw [eraseAt_eq_ofFn [] _ hmmsq.1 ⟨i0, hi0⟩]
  unfold sumAbsQ
  rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl; intro a _
  simp only [Function.comp]
  rw [sum_map_eq (m := k + 1) _ 0 _ (row_length hmmsq _ ((⟨i0, hi0⟩ : Fin (k + 1)).succAbove a).2)]
  apply Finset.sum_congr rfl; intro p _
  rw [← hGm]; rfl
theorem scaled_sq_le_one {k : ℕ} (rN : ℚ) (d : Fin k → ℚ) (hrN0 : 0 < rN)
    (hsum : ∑ a, |d a| ≤ rN) : ∑ a, (1 / rN * d a) ^ 2 ≤ 1 := by
  calc ∑ a, (1 / rN * d a) ^ 2 = (1 / rN) ^ 2 * ∑ a, d a ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ ≤ (1 / rN) ^ 2 * (∑ a, |d a|) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum d) (by positivity)
    _ ≤ (1 / rN) ^ 2 * rN ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)
    _ = 1 := by field_simp
theorem ceil_toNat_ge (T : ℚ) : T ≤ ((⌈T⌉.toNat : ℕ) : ℚ) := by
  have h1 := Int.le_ceil T
  have h2 := Int.self_le_toNat ⌈T⌉
  have h3 : ((⌈T⌉ : ℤ) : ℚ) ≤ (((⌈T⌉.toNat : ℕ) : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at h3
  linarith
theorem child_wf {n k : ℕ} (S : Sec) (H Hi : ZM) (i0 : ℕ) (α : ℤ) (hS : WF n S)
    (hk : S.m = k + 1) (hHi : IsSqM (k + 1) Hi) (hi0 : i0 < k + 1) :
    WF n (child n S H Hi i0 α) ∧ (child n S H Hi i0 α).m = k := by
  obtain ⟨hmn, hX0, _, _, _, _, _⟩ := hS
  have hcm : (child n S H Hi i0 α).m = k := by
    show ((eraseAt (mvQ (castM Hi) S.c) i0).map (fun x => ((rnd x : ℤ) : ℚ))).length = k
    rw [List.length_map, length_eraseAt _ k i0 (by rw [length_mvQ]; simp [castM, hHi.1]) hi0]
  refine ⟨?_, hcm⟩
  set rN : ℕ := ⌈sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten⌉.toNat + S.m + 1
    with hrN
  have hrN0 : (rN : ℚ) ≠ 0 := by positivity
  refine ⟨by rw [hcm]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (vaddZ S.X0 (combZ n S.Mc (smulZ α (colZ H i0)))).length = n
    rw [length_vaddZ, length_combZ, hX0, min_self]
  · show (eraseAt ((List.range S.m).map (fun j => combZ n S.Mc (colZ H j))) i0).length = _
    rw [hcm, length_eraseAt _ k i0 (by simp [hk]) hi0]
  · intro col hcol
    have h1 := mem_of_mem_eraseAt _ _ _ hcol
    simp only [List.mem_map] at h1
    obtain ⟨j, _, rfl⟩ := h1
    exact length_combZ _ _ _
  · show IsSqM _ (idQ (S.m - 1) (rN : ℚ))
    rw [hcm, hk, Nat.add_sub_cancel]; exact isSqM_idQ k _
  · show IsSqM _ (idQ (S.m - 1) (1 / (rN : ℚ)))
    rw [hcm, hk, Nat.add_sub_cancel]; exact isSqM_idQ k _
  · show toMQ _ (idQ (S.m - 1) (rN : ℚ)) * toMQ _ (idQ (S.m - 1) (1 / (rN : ℚ))) = 1
    rw [hcm, hk, Nat.add_sub_cancel, toMQ_idQ, toMQ_idQ, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, mul_one_div_cancel hrN0, one_smul]
theorem cover_core {n k : ℕ} (S : Sec) (H Hi : ZM) (P i0 : ℕ) (hS : WF n S) (hk : S.m = k + 1)
    (hH : IsSqM (k + 1) H) (hHi : IsSqM (k + 1) Hi)
    (hinv : toMZ (k + 1) H * toMZ (k + 1) Hi = 1)
    (hi0 : i0 < k + 1) (hP : (2 * brW S Hi i0 + 2).toNat ≤ P)
    (y : ZV) (hy : y.length = k + 1) (hE : InEll S y) :
    ∃ S' ∈ children n P S H Hi i0, ∃ y' : ZV, y'.length = S'.m ∧
      toOrig n S' y' = toOrig n S y ∧ InEll S' y' := by
  have hS0 := hS
  obtain ⟨hmn, hX0, hMcl, hMc, hB, hBi, hBBi⟩ := hS
  rw [hk] at hB hBi hMcl
  have hBBi' : toMQ (k + 1) S.B * toMQ (k + 1) S.Bi = 1 := hk ▸ hBBi
  have hcl : S.c.length = k + 1 := hk
  let I0 : Fin (k + 1) := ⟨i0, hi0⟩
  set Hz := toMZ (k + 1) H with hHz
  set Hiz := toMZ (k + 1) Hi with hHiz
  set yz : Fin (k + 1) → ℤ := fun l => y.getD l 0 with hyz
  set wv : Fin (k + 1) → ℤ := Hiz *ᵥ yz with hwv
  have hHw : Hz *ᵥ wv = yz := by rw [hwv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  set Bq := toMQ (k + 1) S.B with hBq
  set Biq := toMQ (k + 1) S.Bi with hBiq
  set Hiq := Hiz.map (Int.cast : ℤ → ℚ) with hHiq
  set cq : Fin (k + 1) → ℚ := fun l => S.c.getD l 0 with hcq
  set vq : Fin (k + 1) → ℚ := fun l => (yz l : ℚ) - cq l with hvq
  set u : Fin (k + 1) → ℚ := Biq *ᵥ vq with hu_def
  set G := Hiq * Bq with hG
  have hBu : Bq *ᵥ u = vq := by rw [hu_def, Matrix.mulVec_mulVec, hBBi', Matrix.one_mulVec]
  have hu : ∑ p, u p ^ 2 ≤ 1 := by
    unfold InEll ucoord at hE
    rw [sqNormQ_eq (m := k + 1) _ (by rw [length_mvQ, hBi.1])] at hE
    convert hE using 2 with p
    rw [mvQ_getD _ _ hBi (by rw [length_vsubQ, length_castV, hy, hcl, min_self])]
    simp only [hu_def, Matrix.mulVec, dotProduct]
    congr 1
    apply Finset.sum_congr rfl; intro q _
    rw [getD_vsubQ _ _ _ (by rw [length_castV, hy]; exact q.2) (by rw [hcl]; exact q.2),
      getD_castV]
  have hu1 : ∀ p, |u p| ≤ 1 := by
    intro p
    have : u p ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun q => u q ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)) hu
    rw [abs_le]; constructor <;> nlinarith
  have hdiff : ∀ j, (wv j : ℚ) - (Hiq *ᵥ cq) j = (G *ᵥ u) j := by
    intro j
    rw [hG, ← Matrix.mulVec_mulVec, hBu]
    simp only [hwv, hvq, hHiq, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub,
      Finset.sum_sub_distrib]
    push_cast; rfl
  have hGu : ∀ j, |(G *ᵥ u) j| ≤ ∑ p, |G j p| := by
    intro j
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 p)
  set α : ℤ := wv I0 with hα
  set dv := Hi.getD i0 [] with hdv
  set dc := dotQ (castV dv) S.c with hdc
  have hdcq : dc = (Hiq *ᵥ cq) I0 := by
    rw [hdc, dotQ_eq' (m := k + 1) _ _ (by rw [length_castV, row_length hHi i0 hi0]) hcl]
    simp only [Matrix.mulVec, dotProduct, hHiq, Matrix.map_apply, getD_castV]; rfl
  set s := sqNormQ (mvQ (trQ S.m S.B) (castV dv)) with hsdef
  have htr := isSqM_trQ (m := k + 1) S.B hB.1
  have hs : s = ∑ p, G I0 p ^ 2 := by
    rw [hsdef, hk, sqNormQ_eq (m := k + 1) _ (by rw [length_mvQ, htr.1])]
    apply Finset.sum_congr rfl; intro p _
    rw [mvQ_getD _ _ htr (by rw [length_castV, row_length hHi i0 hi0]), toMQ_trQ _ hB]
    congr 1
    simp only [hG, Matrix.mul_apply, Matrix.transpose_apply, hHiq, Matrix.map_apply, getD_castV]
    apply Finset.sum_congr rfl; intro j _; rw [mul_comm]; rfl
  have ht : ((α : ℚ) - dc) ^ 2 ≤ s := by
    rw [hdcq, hdiff I0, hs]
    simp only [Matrix.mulVec, dotProduct]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => G I0 p) u
    have hG0 : 0 ≤ ∑ p, G I0 p ^ 2 := by positivity
    calc _ ≤ _ := this
      _ ≤ (∑ p, G I0 p ^ 2) * 1 := mul_le_mul_of_nonneg_left hu hG0
      _ = _ := mul_one _
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hW : brW S Hi i0 = ⌊s⌋ + 2 := rfl
  have habs : |(α : ℚ) - dc| < ((⌊s⌋ + 2 : ℤ) : ℚ) := by
    have h1 := Int.lt_floor_add_one s
    have h2 := sq_abs ((α : ℚ) - dc)
    have h3 : 2 * |(α : ℚ) - dc| ≤ s + 1 := by
      nlinarith [sq_nonneg (|(α : ℚ) - dc| - 1), abs_nonneg ((α : ℚ) - dc)]
    push_cast
    linarith
  set a0 := ⌊dc⌋ with ha0
  set W := brW S Hi i0 with hWdef
  have hWs : ((W : ℤ) : ℚ) = ((⌊s⌋ + 2 : ℤ) : ℚ) := by rw [hW]
  have hlo : -W < α - a0 := by
    have h1 := Int.floor_le dc
    have : (-(W : ℚ)) < (α : ℚ) - a0 := by
      rw [abs_lt] at habs; rw [hWs]; linarith [habs.1]
    exact_mod_cast this
  have hhi : α - a0 ≤ W := by
    have h1 := Int.lt_floor_add_one dc
    have : (α : ℚ) - a0 < W + 1 := by
      rw [abs_lt] at habs
      have hb := habs.2
      rw [hWs]; push_cast at hb ⊢; linarith
    have : α - a0 < W + 1 := by exact_mod_cast this
    omega
  have hW2 : 0 ≤ W := by
    have := Int.floor_nonneg.2 hs0; rw [hW]; omega
  set idx : ℤ := α - a0 + W with hidx
  have hidx0 : 0 ≤ idx := by omega
  have hidxP : idx.toNat < min (2 * W + 2).toNat P := by
    rw [lt_min_iff]
    have e1 : ((idx.toNat : ℕ) : ℤ) = idx := Int.toNat_of_nonneg hidx0
    have e2 : (((2 * W + 2).toNat : ℕ) : ℤ) = 2 * W + 2 := Int.toNat_of_nonneg (by omega)
    have h3 : idx.toNat < (2 * W + 2).toNat := by
      have : ((idx.toNat : ℕ) : ℤ) < (((2 * W + 2).toNat : ℕ) : ℤ) := by rw [e1, e2]; omega
      exact_mod_cast this
    exact ⟨h3, lt_of_lt_of_le h3 hP⟩
  have hmem : child n S H Hi i0 α ∈ children n P S H Hi i0 := by
    rw [children_eq, List.mem_map]
    refine ⟨idx.toNat, List.mem_range.2 hidxP, ?_⟩
    rw [← hdv, ← hdc, ← ha0, ← hWdef, Int.toNat_of_nonneg hidx0, hidx]
    congr 1; ring
  have hcw := child_wf S H Hi i0 α hS0 hk hHi hi0
  refine ⟨child n S H Hi i0 α, hmem, List.ofFn (fun a : Fin k => wv (I0.succAbove a)), ?_, ?_, ?_⟩
  · rw [hcw.2, List.length_ofFn]
  · have eX : (child n S H Hi i0 α).X0 = vaddZ S.X0 (combZ n S.Mc (smulZ α (colZ H i0))) := rfl
    have eM : (child n S H Hi i0 α).Mc =
        List.ofFn (fun a : Fin k => combZ n S.Mc (colZ H (I0.succAbove a))) := by
      show eraseAt ((List.range S.m).map (fun j => combZ n S.Mc (colZ H j))) i0 = _
      rw [eraseAt_eq_ofFn [] _ (by simp [hk]) I0]
      congr 1; funext a
      rw [getD_range_map _ _ [] _ (by rw [hk]; exact (I0.succAbove a).2)]
    have hX0' : (child n S H Hi i0 α).X0.length = n := hcw.1.2.1
    unfold toOrig
    apply list_ext_getD 0 _ _ n (by rw [length_vaddZ, length_combZ, hX0', min_self])
      (by rw [length_vaddZ, length_combZ, hX0, min_self])
    intro t ht
    rw [getD_vaddZ _ _ _ (by rw [hX0']; exact ht) (by rw [length_combZ]; exact ht),
      getD_vaddZ _ _ _ (by rw [hX0]; exact ht) (by rw [length_combZ]; exact ht), eX,
      getD_vaddZ _ _ _ (by rw [hX0]; exact ht) (by rw [length_combZ]; exact ht), eM,
      getD_combZ (m := k + 1) n S.Mc _ hMcl (by rw [length_smulZ, length_colZ, hH.1]) t ht,
      getD_combZ (m := k) n _ _ (List.length_ofFn) (List.length_ofFn) t ht,
      getD_combZ (m := k + 1) n S.Mc y hMcl hy t ht]
    set Mt : Fin (k + 1) → ℤ := fun l => (S.Mc.getD l []).getD t 0 with hMt
    have e1 : ∀ a : Fin k, ((List.ofFn (fun a : Fin k => combZ n S.Mc (colZ H (I0.succAbove a)))).getD a []).getD t 0 =
        ∑ l, Mt l * Hz l (I0.succAbove a) := by
      intro a
      rw [getD_ofFn', getD_combZ (m := k + 1) n S.Mc _ hMcl (by rw [length_colZ, hH.1]) t ht]
      apply Finset.sum_congr rfl; intro l _
      rw [getD_colZ]; rfl
    have e2 : ∀ a : Fin k, (List.ofFn (fun a : Fin k => wv (I0.succAbove a))).getD a 0 =
        wv (I0.succAbove a) := by
      intro a; rw [getD_ofFn']
    have e3 : ∀ l : Fin (k + 1), (smulZ α (colZ H i0)).getD l 0 = α * Hz l I0 := by
      intro l; rw [getD_smulZ, getD_colZ]; rfl
    have e4 : ∀ l : Fin (k + 1), y.getD l 0 =
        Hz l I0 * wv I0 + ∑ a, Hz l (I0.succAbove a) * wv (I0.succAbove a) := by
      intro l
      have := congrFun hHw l
      simp only [Matrix.mulVec, dotProduct] at this
      rw [Fin.sum_univ_succAbove _ I0] at this
      exact this.symm
    simp only [e1, e2, e3, e4]
    have e5 : ∑ a : Fin k, (∑ l, Mt l * Hz l (I0.succAbove a)) * wv (I0.succAbove a) =
        ∑ l, Mt l * ∑ a : Fin k, Hz l (I0.succAbove a) * wv (I0.succAbove a) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [e5, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro l _
    rw [hα]; ring
  · set rN : ℕ := ⌈sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten⌉.toNat + S.m + 1
      with hrN
    have eBi : (child n S H Hi i0 α).Bi = idQ k (1 / (rN : ℚ)) := by
      show idQ (S.m - 1) (1 / (rN : ℚ)) = _; rw [show S.m - 1 = k by omega]
    have hw0 : (mvQ (castM Hi) S.c).length = k + 1 := by
      rw [length_mvQ]; simp [castM, hHi.1]
    have ec : (child n S H Hi i0 α).c = List.ofFn (fun a : Fin k =>
        ((rnd ((Hiq *ᵥ cq) (I0.succAbove a)) : ℤ) : ℚ)) := by
      show ((eraseAt (mvQ (castM Hi) S.c) i0).map (fun x => ((rnd x : ℤ) : ℚ))) = _
      rw [eraseAt_eq_ofFn 0 _ hw0 I0, List.map_ofFn]
      congr 1; funext a
      simp only [Function.comp]
      congr 2
      rw [mvQ_getD _ _ (isSqM_castM Hi hHi) hcl, toMQ_castM]
      simp only [Matrix.mulVec, dotProduct, hHiq, hcq]
      rfl
    set d : Fin k → ℚ := fun a => (wv (I0.succAbove a) : ℚ) -
      ((rnd ((Hiq *ᵥ cq) (I0.succAbove a)) : ℤ) : ℚ) with hd
    unfold InEll ucoord
    rw [eBi, ec]
    have hlv : (vsubQ (castV (List.ofFn (fun a : Fin k => wv (I0.succAbove a))))
        (List.ofFn (fun a : Fin k => ((rnd ((Hiq *ᵥ cq) (I0.succAbove a)) : ℤ) : ℚ)))).length = k := by
      rw [length_vsubQ, length_castV]; simp
    rw [sqNormQ_eq (m := k) _ (by rw [length_mvQ]; exact (isSqM_idQ k _).1)]
    have e1 : ∀ a : Fin k, (mvQ (idQ k (1 / (rN : ℚ)))
        (vsubQ (castV (List.ofFn (fun a : Fin k => wv (I0.succAbove a))))
          (List.ofFn (fun a : Fin k => ((rnd ((Hiq *ᵥ cq) (I0.succAbove a)) : ℤ) : ℚ))))).getD a 0 =
        1 / (rN : ℚ) * d a := by
      intro a
      rw [getD_mvQ_idQ _ _ hlv, getD_vsubQ _ _ _ (by rw [length_castV]; simp) (by simp),
        getD_castV, getD_ofFn', getD_ofFn']
    rw [Finset.sum_congr rfl (fun a _ => by rw [e1 a])]
    have hT : sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten =
        ∑ a : Fin k, ∑ p, |G (I0.succAbove a) p| := by
      rw [hk]; exact sumAbs_eraseAt_mmQ Hi S.B i0 hi0 hHi hB
    have hda : ∀ a, |d a| ≤ ∑ p, |G (I0.succAbove a) p| + 1 / 2 := by
      intro a
      have h1 := hdiff (I0.succAbove a)
      have h2 := hGu (I0.succAbove a)
      have h3 := rnd_close ((Hiq *ᵥ cq) (I0.succAbove a))
      have : d a = ((wv (I0.succAbove a) : ℚ) - (Hiq *ᵥ cq) (I0.succAbove a)) +
          ((Hiq *ᵥ cq) (I0.succAbove a) - ((rnd ((Hiq *ᵥ cq) (I0.succAbove a)) : ℤ) : ℚ)) := by
        rw [hd]; ring
      rw [this, h1]
      exact (abs_add_le _ _).trans (add_le_add h2 h3)
    have hsum : ∑ a, |d a| ≤ (rN : ℚ) := by
      have hceil := ceil_toNat_ge (sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten)
      calc ∑ a, |d a| ≤ ∑ a : Fin k, (∑ p, |G (I0.succAbove a) p| + 1 / 2) :=
            Finset.sum_le_sum fun a _ => hda a
        _ = sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten + k / 2 := by
            rw [Finset.sum_add_distrib, hT]; simp; ring
        _ ≤ (rN : ℚ) := by
            rw [hrN]; push_cast
            have : (k : ℚ) / 2 ≤ (S.m : ℚ) := by rw [hk]; push_cast; linarith
            linarith
    have hrN0 : (0 : ℚ) < rN := by positivity
    exact scaled_sq_le_one _ d hrN0 hsum
theorem thin_cover' {n : ℕ} (S : Sec) (H Hi : ZM) (P i0 : ℕ) (hS : WF n S) (hm : 0 < S.m)
    (hH : IsSqM S.m H) (hHi : IsSqM S.m Hi) (hinv : toMZ S.m H * toMZ S.m Hi = 1)
    (hi0 : i0 < S.m) (hP : (2 * brW S Hi i0 + 2).toNat ≤ P) :
    (∀ S' ∈ children n P S H Hi i0, WF n S' ∧ S'.m = S.m - 1) ∧
    ∀ y : ZV, y.length = S.m → InEll S y →
      ∃ S' ∈ children n P S H Hi i0, ∃ y' : ZV, y'.length = S'.m ∧
        toOrig n S' y' = toOrig n S y ∧ InEll S' y' := by
  obtain ⟨k, hk⟩ : ∃ k, S.m = k + 1 := ⟨S.m - 1, by omega⟩
  have hH' : IsSqM (k + 1) H := hk ▸ hH
  have hHi' : IsSqM (k + 1) Hi := hk ▸ hHi
  have hinv' : toMZ (k + 1) H * toMZ (k + 1) Hi = 1 := hk ▸ hinv
  have hi0' : i0 < k + 1 := hk ▸ hi0
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rw [children_eq, List.mem_map] at hS'
    obtain ⟨idx, _, rfl⟩ := hS'
    obtain ⟨h1, h2⟩ := child_wf S H Hi i0 _ hS hk hHi' hi0'
    exact ⟨h1, by rw [h2, hk, Nat.add_sub_cancel]⟩
  · intro y hy hE
    exact cover_core S H Hi P i0 hS hk hH' hHi' hinv' hi0' hP y (hk ▸ hy) hE
end FourBlockIP350.CV.LB
end
namespace FourBlockIP350.CV
theorem lll_unimod : type_of% @FourBlockIP350.CV.LB.lll_unimod' := @FourBlockIP350.CV.LB.lll_unimod'
theorem tau_defect : type_of% @FourBlockIP350.CV.LB.tau_defect' := @FourBlockIP350.CV.LB.tau_defect'
theorem branch_count : type_of% @FourBlockIP350.CV.LB.branch_count' := @FourBlockIP350.CV.LB.branch_count'
theorem thin_cover : type_of% @FourBlockIP350.CV.LB.thin_cover' := @FourBlockIP350.CV.LB.thin_cover'
theorem need_facts : type_of% @FourBlockIP350.CV.LB.need_facts' := @FourBlockIP350.CV.LB.need_facts'
end FourBlockIP350.CV


