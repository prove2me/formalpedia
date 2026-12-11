-- Prove2me | solution 1 for SpecBeyondKW.lemma_4_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:28:52.443853+00:00
-- url     : https://prove2.me/submissions/af96b334-5b3f-414e-aa22-d120d5f98939
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a3.hex_92.Thm_SpecBeyondKW_lemma_4_3

noncomputable section
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace SpecBeyondKW

private theorem affine_inv_bound {s l : ℝ} (hs : |s| < 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - s * l ∧ (1 - s * l)⁻¹ ≤ 1 + s * l + (s ^ 2 / (1 - |s|)) * l ^ 2 := by
  have habs : |s * l| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hl.2
  have hden : 0 < 1 - s * l := by linarith [le_abs_self (s * l)]
  have hsa : 0 < 1 - |s| := by linarith
  have hden' : 1 - |s| ≤ 1 - s * l := by linarith [le_abs_self (s * l)]
  refine ⟨hden, ?_⟩
  calc
    (1 - s * l)⁻¹ = 1 + s * l + ((s * l) ^ 2) * (1 - s * l)⁻¹ := by field_simp; ring
    _ ≤ 1 + s * l + ((s * l) ^ 2) * (1 - |s|)⁻¹ := by
      gcongr
    _ = _ := by ring

private theorem scalar_mgf_bound {ι : Type} [Fintype ι] (s : ℝ) (hs : |s| < 1)
    (l w : ι → ℝ) (hl : ∀ i, l i ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (n : ℕ) :
    (∏ i, (1 - s * l i))⁻¹ * (∑ i, w i * (1 - s * l i)⁻¹) ^ n *
      ((∏ i, (1 - (-s) * l i))⁻¹ * (∑ i, w i * (1 - (-s) * l i)⁻¹) ^ n) ≤
    Real.exp (s ^ 2 / (1 - |s|) * ((∑ i, l i ^ 2) + 2 * n * (∑ i, w i * l i ^ 2))) := by
  let c := s ^ 2 / (1 - |s|)
  let b := ∑ i, w i * l i ^ 2
  have hs' : |-s| < 1 := by simpa using hs
  have hp i := (affine_inv_bound hs (hl i)).1
  have hm i := (affine_inv_bound hs' (hl i)).1
  have hdet : (∏ i, (1 - s * l i))⁻¹ * (∏ i, (1 - (-s) * l i))⁻¹ ≤
      Real.exp (c * ∑ i, l i ^ 2) := by
    rw [← mul_inv, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _; exact inv_nonneg.mpr (mul_nonneg (hp i).le (hm i).le)
    · intro i _
      have hnon : 0 ≤ (s * l i)^2 := sq_nonneg _
      have hprod : (1 - s * l i) * (1 - (-s) * l i) = 1 - (s * l i)^2 := by ring
      have hden : 0 < 1 - (s * l i)^2 := hprod ▸ mul_pos (hp i) (hm i)
      have hden' : 0 < 1 - |s| := by linarith
      have habs : |s * l i| ≤ |s| := by
        rw [abs_mul, abs_of_nonneg (hl i).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hl i).2
      have hsq : (s * l i)^2 ≤ |s| := by
        rw [← sq_abs]
        nlinarith [mul_nonneg (abs_nonneg (s * l i)) (show 0 ≤ 1 - |s * l i| by linarith)]
      rw [hprod]
      calc
        (1 - (s * l i)^2)⁻¹ = 1 + (s * l i)^2 / (1 - (s * l i)^2) := by rw [one_add_div hden.ne', ← one_div]; congr 1; ring
        _ ≤ 1 + (s * l i)^2 / (1 - |s|) := by gcongr
        _ ≤ Real.exp (c * l i ^ 2) := by
          convert Real.add_one_le_exp (c * l i ^ 2) using 1; dsimp [c]; ring
  let x (a : ℝ) := ∑ i, w i * (1 - a * l i)⁻¹
  have hx a (ha : |a| < 1) : 0 ≤ x a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (inv_nonneg.mpr (affine_inv_bound ha (hl i)).1.le)
  have hlinear a (ha : |a| < 1) : x a ≤ 1 + a * (∑ i, w i * l i) + a ^ 2 / (1 - |a|) * b := by
    calc
      x a ≤ ∑ i, w i * (1 + a * l i + (a ^ 2 / (1 - |a|)) * l i ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (affine_inv_bound ha (hl i)).2 (hw i)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hsum, b, Finset.mul_sum]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
  have hminus : x (-s) ≤ 1 - s * (∑ i, w i * l i) + c * b := by
    simpa [c, abs_neg, neg_sq, neg_mul, sub_eq_add_neg] using hlinear (-s) hs'
  have hplus : x s ≤ 1 + s * (∑ i, w i * l i) + c * b := hlinear s hs
  have hquad : x s * x (-s) ≤ Real.exp (2 * (c * b)) := by
    calc
      x s * x (-s) ≤ (1 + s * (∑ i, w i * l i) + c * b) *
          (1 - s * (∑ i, w i * l i) + c * b) :=
        mul_le_mul hplus hminus (hx _ hs') ((hx _ hs).trans hplus)
      _ ≤ (1 + c * b)^2 := by nlinarith [sq_nonneg (s * ∑ i, w i * l i)]
      _ ≤ (Real.exp (c * b))^2 := by
        apply pow_le_pow_left₀ _ (by simpa [add_comm] using Real.add_one_le_exp (c * b)) _
        have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
        have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
        linarith [mul_nonneg hc hb]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  change _ * x s ^ n * (_ * x (-s) ^ n) ≤ _
  calc
    _ = ((∏ i, (1 - s * l i))⁻¹ * (∏ i, (1 - (-s) * l i))⁻¹) * (x s * x (-s))^n := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * ∑ i, l i ^ 2) * Real.exp (2 * (c * b)) ^ n := by
      exact mul_le_mul hdet (pow_le_pow_left₀ (mul_nonneg (hx _ hs) (hx _ hs')) hquad _) (pow_nonneg (mul_nonneg (hx _ hs) (hx _ hs')) _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; change _ = c * (_ + 2 * ↑n * b); ring

private theorem spectral_sums {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (a : ι → ℝ) (u : ι → ℂ) :
    let A := Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (a i : ℂ))
    let v := (star (U : Matrix ι ι ℂ)) *ᵥ u
    A.det.re = ∏ i, a i ∧ rtr A = ∑ i, a i ∧
      (star u ⬝ᵥ (A *ᵥ u)).re = ∑ i, ‖v i‖ ^ 2 * a i := by
  dsimp only
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  let V : Matrix ι ι ℂ := U
  change (V * diagonal (fun i => (a i : ℂ)) * star V).det.re = _ ∧
    rtr (V * diagonal (fun i => (a i : ℂ)) * star V) = _ ∧ _
  have hV : star V * V = 1 := Unitary.coe_star_mul_self U
  have hd : (star V).det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (star V).det, ← mul_assoc, hd, one_mul,
      Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  constructor
  · unfold rtr
    rw [Matrix.trace_mul_comm, ← mul_assoc, hV, one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  · change (star u ⬝ᵥ ((V * diagonal (fun i => (a i : ℂ)) * star V) *ᵥ u)).re = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    rw [show star u ᵥ* V = star (star V *ᵥ u) by
      rw [Matrix.star_mulVec]
      change _ = star u ᵥ* star (star V)
      rw [star_star]]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Matrix.mulVec_diagonal, Complex.star_def]
    change (∑ i, (conj ((star V *ᵥ u) i) * ((a i : ℂ) * (star V *ᵥ u) i)).re) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm (conj ((star V *ᵥ u) i)) (↑(a i)), mul_assoc,
      mul_comm (conj ((star V *ᵥ u) i)) ((star V *ᵥ u) i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm, Unitary.coe_star]

private theorem rtr_pure_eq_expect {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    rtr (A * MixedCloning.Optimal.pure u) = (star u ⬝ᵥ (A *ᵥ u)).re := by
  unfold rtr Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, MixedCloning.Optimal.pure, Matrix.mulVec, Pi.star_apply, Complex.star_def, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem spectral_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) :
    (Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (a i : ℂ)))⁻¹ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => ((a i)⁻¹ : ℝ)) := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, ← map_one (Unitary.conjStarAlgAut ℂ _ U), Matrix.diagonal_mul_diagonal]
  congr 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  simp [Complex.ofReal_inv, ha i]

private theorem quadratic_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (u : ι → ℂ) (hu : IsUnitVec u) :
    ∑ i, ‖((star (U : Matrix ι ι ℂ)) *ᵥ u) i‖ ^ 2 = 1 := by
  have h := (spectral_sums U (fun _ => 1) u).2.2
  have hone : diagonal (fun _ : ι => (↑(1 : ℝ) : ℂ)) = 1 := by simp
  rw [hone, map_one, one_mulVec] at h
  simp only [mul_one] at h
  rw [← h]
  unfold IsUnitVec at hu
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  simp_rw [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hu

end SpecBeyondKW

open SpecBeyondKW

set_option maxHeartbeats 500000 in
theorem solution (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun p : ℝ × ℝ => Real.exp (t * (p.1 - p.2)))
        ((zLaw D n O u).prod (zLaw D n O u)) ∧
      ∫ p, Real.exp (t * (p.1 - p.2)) ∂((zLaw D n O u).prod (zLaw D n O u)) ≤
        Real.exp ((t ^ 2 / (n : ℝ) ^ 2) / (1 - |t| / n) *
          (rtr (O * O) + 2 * n * rtr (O * O * MixedCloning.Optimal.pure u))) := by
  let _ : NeZero D := ⟨Nat.ne_of_gt hD⟩
  have ht' : |-t| < n := by simpa using ht
  have hzfin : IsFiniteMeasure (zLaw D n O u) := by
    have hzero := (lemma_4_3 D n hD hn u hu O hO hOn 0 (by simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n))).1
    exact (integrable_const_iff_isFiniteMeasure (show (1 : ℝ) ≠ 0 by norm_num)).mp (by simpa using hzero)
  obtain ⟨hp, hpm⟩ := lemma_4_3 D n hD hn u hu O hO hOn t ht
  obtain ⟨hm, hmm⟩ := lemma_4_3 D n hD hn u hu O hO hOn (-t) ht'
  have hmul (p : ℝ × ℝ) : Real.exp (t * (p.1 - p.2)) = Real.exp (t * p.1) * Real.exp (-t * p.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hmul]
  refine ⟨hp.mul_prod hm, ?_⟩
  rw [integral_prod_mul (fun z : ℝ => Real.exp (t * z)) (fun z : ℝ => Real.exp (-t * z)), hpm, hmm]
  let U := hO.isHermitian.eigenvectorUnitary
  let l := hO.isHermitian.eigenvalues
  let w (i : Fin D) := ‖((star (U : Matrix (Fin D) (Fin D) ℂ)) *ᵥ u) i‖ ^ 2
  let S := Unitary.conjStarAlgAut ℂ _ U
  have hO' : O = S (diagonal fun i => (l i : ℂ)) := hO.isHermitian.spectral_theorem
  have hl i : l i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hO.eigenvalues_nonneg i, ?_⟩
    have hmem : (l i : ℂ) ∈ spectrum ℂ O := by
      rw [hO.isHermitian.spectrum_eq_image_range]
      exact ⟨l i, ⟨i, rfl⟩, rfl⟩
    have hnorm := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hO.eigenvalues_nonneg i)] at hnorm
    exact hnorm.trans hOn
  have hspectral (a : ℝ) : 1 - (a : ℂ) • O = S (diagonal fun i => ((1 - a * l i : ℝ) : ℂ)) := by
    rw [hO', ← map_one S, ← map_smul S, ← map_sub]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, h]
  have hres (a : ℝ) (ha : |a| < 1) :
      ((1 - (a : ℂ) • O).det.re)⁻¹ *
        ((star u ⬝ᵥ ((1 - (a : ℂ) • O)⁻¹ *ᵥ u)).re) ^ n =
      (∏ i, (1 - a * l i))⁻¹ * (∑ i, w i * (1 - a * l i)⁻¹) ^ n := by
    rw [hspectral a, (spectral_sums U (fun i => 1 - a * l i) u).1]
    change _ * ((star u ⬝ᵥ ((Unitary.conjStarAlgAut ℂ _ U _)⁻¹ *ᵥ u)).re) ^ n = _
    rw [spectral_inv U _ (fun i => (affine_inv_bound ha (hl i)).1.ne'),
      (spectral_sums U (fun i => (1 - a * l i)⁻¹) u).2.2]
  have hsq : O * O = S (diagonal fun i => ((l i ^ 2 : ℝ) : ℂ)) := by
    rw [hO', ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  have htrace := (spectral_sums U (fun i => l i ^ 2) u).2.1
  have hquad := (spectral_sums U (fun i => l i ^ 2) u).2.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := t / n
  have ha : |a| < 1 := by rw [abs_div, abs_of_pos hn', div_lt_one hn']; exact ht
  have ha' : |-a| < 1 := by simpa using ha
  rw [show (-t / (n : ℝ)) = -a by simp [a, neg_div], hres a ha, hres (-a) ha']
  rw [rtr_pure_eq_expect, hsq]
  change _ ≤ Real.exp (_ * (rtr (Unitary.conjStarAlgAut ℂ _ U _) +
    2 * ↑n * (star u ⬝ᵥ ((Unitary.conjStarAlgAut ℂ _ U _) *ᵥ u)).re))
  rw [htrace, hquad]
  have hcoef : a ^ 2 / (1 - |a|) = (t ^ 2 / (n : ℝ) ^ 2) / (1 - |t| / n) := by
    rw [show a = t / (n : ℝ) from rfl, div_pow, abs_div, abs_of_pos hn']
  rw [← hcoef]
  exact scalar_mgf_bound a ha l w hl (fun _ => sq_nonneg _) (quadratic_unitary U u hu) n
