-- Prove2me | solution 1 for FourierRankQLB.lemma_4_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:21:57.705845+00:00
-- url     : https://prove2.me/submissions/f53919fb-0c0c-43b4-b726-89c78a594584
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_29.hex_a6.Def_FourierRankQLB_Zstat
import Definitions.hex_78.hex_f5.Def_FourierRankQLB_signObj
import Definitions.hex_fb.hex_ce.Def_FourierRankQLB_signAvg
import Definitions.hex_e0.hex_d4.Def_FourierRankQLB_muPlus
import Definitions.hex_2b.hex_94.Def_FourierRankQLB_muMinus
import Definitions.hex_b9.hex_fb.Def_FourierRankQLB_alpha
import Theorems.hex_c5.hex_2d.Thm_FourierRankQLB_lemma_3_7
import Theorems.hex_d3.hex_5c.Thm_FourierRankQLB_lemma_4_6

open Matrix Polynomial
open scoped ComplexOrder

namespace L47Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

/-- Jacobi's formula for the characteristic polynomial: `p'(x) = p(x) · tr((x - M)⁻¹)`. -/
theorem charpoly_derivative_eval (M : Matrix n n K) (x : K) (hx : (charpoly M).eval x ≠ 0) :
    (charpoly M).derivative.eval x =
      (charpoly M).eval x * trace ((scalar n x - M)⁻¹) := by
  set N : Matrix n n K := scalar n x - M with hN
  have hdetN : N.det = (charpoly M).eval x := by rw [eval_charpoly]
  have hNunit : IsUnit N.det := by rw [hdetN]; exact Ne.isUnit hx
  -- the shifted characteristic polynomial
  have hcomp : (charpoly M).comp (X + C x) = det ((X : K[X]) • (1 : Matrix n n K[X]) + N.map C) := by
    unfold charpoly
    rw [show ((charmatrix M).det).comp (X + C x) = (Polynomial.compRingHom (X + C x)) (charmatrix M).det
      from rfl, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, charmatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, hN, Matrix.sub_apply, scalar_apply, Matrix.diagonal_apply]
    split_ifs with h
    · simp [h, Polynomial.compRingHom]
      ring
    · simp [h, Polynomial.compRingHom]
  have hfact : (X : K[X]) • (1 : Matrix n n K[X]) + N.map C =
      N.map C * (1 + (X : K[X]) • (N⁻¹).map C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ hNunit, Matrix.map_one _ (map_zero C) (map_one C), add_comm]
  have hdet : det ((X : K[X]) • (1 : Matrix n n K[X]) + N.map C) =
      C N.det * det (1 + (X : K[X]) • (N⁻¹).map C) := by
    rw [hfact, det_mul]
    congr 1
    exact (RingHom.map_det C N).symm
  have hderiv : ((charpoly M).comp (X + C x)).derivative.eval 0 = (charpoly M).derivative.eval x := by
    rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
      eval_comp, eval_add, eval_X, eval_C, zero_add]
  rw [← hderiv, hcomp, hdet, derivative_C_mul, eval_C_mul, derivative_det_one_add_X_smul, hdetN]

/-- the trace of a real resolvent as a sum over the complex eigenvalues -/
theorem trace_resolvent (M : Matrix n n ℝ) (r : ℝ) (hr : (charpoly M).eval r ≠ 0) :
    ((trace ((scalar n r - M)⁻¹) : ℝ) : ℂ) =
      ((charpoly (M.map (algebraMap ℝ ℂ))).roots.map fun z => 1 / ((r : ℂ) - z)).sum := by
  have h1 := charpoly_derivative_eval M r hr
  have htr : trace ((scalar n r - M)⁻¹) = (charpoly M).derivative.eval r / (charpoly M).eval r := by
    rw [h1, mul_div_cancel_left₀ _ hr]
  have hmap : charpoly (M.map (algebraMap ℝ ℂ)) = (charpoly M).map (algebraMap ℝ ℂ) :=
    charpoly_map M (algebraMap ℝ ℂ)
  have hev : ∀ q : ℝ[X], (q.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((q.eval r : ℝ) : ℂ) := by
    intro q
    rw [eval_map, show (r : ℂ) = algebraMap ℝ ℂ r from rfl, eval₂_at_apply]
    rfl
  have hne : ((charpoly M).map (algebraMap ℝ ℂ)).eval (r : ℂ) ≠ 0 := by
    rw [hev]; exact_mod_cast hr
  have hsplit := (IsAlgClosed.splits ((charpoly M).map (algebraMap ℝ ℂ))).eval_derivative_div_eval_of_ne_zero hne
  rw [hmap, ← hsplit, derivative_map, hev, hev, htr]
  push_cast
  rfl

end L47Aux

namespace L47Aux

/-- eigenvalues of a real orthogonal matrix lie on the unit circle -/
theorem root_norm_eq_one {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (z : ℂ)
    (hz : z ∈ (charpoly (Q.map (algebraMap ℝ ℂ))).roots) : ‖z‖ = 1 := by
  set Qc := Q.map (algebraMap ℝ ℂ) with hQc
  have hroot : (charpoly Qc).eval z = 0 := (mem_roots (charpoly_monic Qc).ne_zero).1 hz
  rw [eval_charpoly] at hroot
  obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hQv : Qc *ᵥ v = z • v := by
    have h := hzv
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    rw [← h]
    ext i
    simp [scalar_apply, Matrix.mulVec_diagonal]
  have hunit : Qcᴴ * Qc = 1 := by
    have : Qcᴴ * Qc = (Qᵀ * Q).map (algebraMap ℝ ℂ) := by
      ext i j
      simp only [hQc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.transpose_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.conj_ofReal]
    rw [this, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hnorm : star (Qc *ᵥ v) ⬝ᵥ (Qc *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
  rw [hQv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at hnorm
  have hne : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have h1 : star z * z = 1 := by
    have := hnorm
    rw [← sub_eq_zero, ← sub_one_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  have h2 : (Complex.normSq z : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact h1
  have h3 : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h2
  have h4 := norm_nonneg z
  nlinarith


lemma scalar_eq_smul {d : ℕ} (r : ℝ) : scalar (Fin d) r = r • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

lemma charpoly_eval_ne {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (r : ℝ)
    (hr : r ^ 2 ≠ 1) : (charpoly Q).eval r ≠ 0 := by
  rw [eval_charpoly]
  intro h0
  obtain ⟨x, hx, hrx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hQx : Q *ᵥ x = r • x := by
    rw [Matrix.sub_mulVec, sub_eq_zero, scalar_eq_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at hrx
    exact hrx.symm
  have horth : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
      Matrix.vecMul_one]
  rw [hQx, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at horth
  have hxx : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.1 h)
  apply hr
  have : (r * r - 1) * (x ⬝ᵥ x) = 0 := by rw [sub_mul, horth, one_mul, sub_self]
  have := (mul_eq_zero.1 this).resolve_right hxx
  nlinarith

/-- partial fractions for `A = c + (Q + Qᵀ)/4` -/
lemma AQ_inv_partial {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (c r₁ r₂ : ℝ)
    (hsum : r₁ + r₂ = -4 * c) (hprod : r₁ * r₂ = 1) (hne : r₁ ≠ r₂)
    (h1 : (charpoly Q).eval r₁ ≠ 0) (h2 : (charpoly Q).eval r₂ ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 4 : ℝ) • (Q + Qᵀ))⁻¹ =
      (-4 * r₁ / (r₁ - r₂)) • (scalar (Fin d) r₁ - Q)⁻¹ +
        (4 * r₂ / (r₁ - r₂)) • (scalar (Fin d) r₂ - Q)⁻¹ := by
  set P₁ := (scalar (Fin d) r₁ - Q)⁻¹ with hP₁
  set P₂ := (scalar (Fin d) r₂ - Q)⁻¹ with hP₂
  have hu1 : IsUnit (scalar (Fin d) r₁ - Q).det := by rw [← eval_charpoly]; exact Ne.isUnit h1
  have hu2 : IsUnit (scalar (Fin d) r₂ - Q).det := by rw [← eval_charpoly]; exact Ne.isUnit h2
  have hP1 : (scalar (Fin d) r₁ - Q) * P₁ = 1 := Matrix.mul_nonsing_inv _ hu1
  have hP2 : (scalar (Fin d) r₂ - Q) * P₂ = 1 := Matrix.mul_nonsing_inv _ hu2
  rw [scalar_eq_smul] at hP1 hP2
  have hcomm : (r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₂ • 1 - Q) =
      (r₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₁ • 1 - Q) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, mul_comm r₁ r₂]
    module
  have hA : c • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 4 : ℝ) • (Q + Qᵀ) =
      (1 / 4 : ℝ) • (Qᵀ * ((r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₂ • 1 - Q))) := by
    have e : Qᵀ * ((r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₂ • 1 - Q)) =
        (r₁ * r₂) • Qᵀ - (r₁ + r₂) • (Qᵀ * Q) + (Qᵀ * Q) * Q := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, Matrix.mul_assoc, add_smul]
      module
    rw [e, hQ, hprod, hsum, Matrix.one_mul, one_smul]
    module
  have hAP1 : (1 / 4 : ℝ) • (Qᵀ * ((r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₂ • 1 - Q))) * P₁
      = (1 / 4 : ℝ) • (Qᵀ * (r₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q)) := by
    rw [hcomm, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hP1, Matrix.mul_one]
  have hAP2 : (1 / 4 : ℝ) • (Qᵀ * ((r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) * (r₂ • 1 - Q))) * P₂
      = (1 / 4 : ℝ) • (Qᵀ * (r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q)) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hP2, Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  rw [hA, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hAP1, hAP2]
  have hr : r₁ - r₂ ≠ 0 := sub_ne_zero.2 hne
  have e2 : (-4 * r₁ / (r₁ - r₂)) • ((1 / 4 : ℝ) • (Qᵀ * (r₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))) +
      (4 * r₂ / (r₁ - r₂)) • ((1 / 4 : ℝ) • (Qᵀ * (r₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))) =
      ((-4 * r₁ / (r₁ - r₂) * (1 / 4) * r₂ + 4 * r₂ / (r₁ - r₂) * (1 / 4) * r₁) • Qᵀ) +
      ((4 * r₁ / (r₁ - r₂) * (1 / 4) - 4 * r₂ / (r₁ - r₂) * (1 / 4)) • (Qᵀ * Q)) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
    module
  rw [e2, hQ]
  have c1 : -4 * r₁ / (r₁ - r₂) * (1 / 4) * r₂ + 4 * r₂ / (r₁ - r₂) * (1 / 4) * r₁ = 0 := by
    field_simp; ring
  have c2 : 4 * r₁ / (r₁ - r₂) * (1 / 4) - 4 * r₂ / (r₁ - r₂) * (1 / 4) = 1 := by
    field_simp
  rw [c1, c2, zero_smul, zero_add, one_smul]


lemma scalar_identity (c r₁ r₂ : ℝ) (hsum : r₁ + r₂ = -4 * c) (hprod : r₁ * r₂ = 1)
    (hne : r₁ ≠ r₂) (z : ℂ) (hnorm : ‖z‖ = 1) (hd1 : (r₁ : ℂ) - z ≠ 0) (hd2 : (r₂ : ℂ) - z ≠ 0)
    (hpos : 0 < c + z.re / 2) :
    ((-4 * r₁ / (r₁ - r₂) : ℝ) : ℂ) * (1 / ((r₁ : ℂ) - z)) +
      ((4 * r₂ / (r₁ - r₂) : ℝ) : ℂ) * (1 / ((r₂ : ℂ) - z)) = ((1 / (c + z.re / 2) : ℝ) : ℂ) := by
  have hz1 : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hzne : z ≠ 0 := by intro h; rw [h] at hnorm; simp at hnorm
  have hconj : (starRingEnd ℂ) z = z⁻¹ := eq_inv_of_mul_eq_one_right hz1
  have hre : ((z.re : ℝ) : ℂ) = (z + z⁻¹) / 2 := by rw [Complex.re_eq_add_conj, hconj]
  have hr : (r₁ : ℂ) - r₂ ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  have hden : (c : ℂ) + (z.re : ℂ) / 2 ≠ 0 := by exact_mod_cast hpos.ne'
  have hsumC : (r₁ : ℂ) + r₂ = -4 * c := by exact_mod_cast hsum
  have hprodC : (r₁ : ℂ) * r₂ = 1 := by exact_mod_cast hprod
  have hD : ((r₁ : ℂ) - z) * (r₂ - z) = z ^ 2 + 4 * c * z + 1 := by
    linear_combination hprodC - z * hsumC
  have hDne : (z ^ 2 + 4 * c * z + 1 : ℂ) ≠ 0 := by rw [← hD]; exact mul_ne_zero hd1 hd2
  push_cast
  rw [hre] at hden ⊢
  have e1 : -4 * (r₁ : ℂ) / (r₁ - r₂) * (1 / (r₁ - z)) + 4 * r₂ / (r₁ - r₂) * (1 / (r₂ - z)) =
      (-4 * r₁ / (r₁ - r₂) * (r₂ - z) + 4 * r₂ / (r₁ - r₂) * (r₁ - z)) / ((r₁ - z) * (r₂ - z)) := by
    field_simp
  have e2 : -4 * (r₁ : ℂ) / (r₁ - r₂) * (r₂ - z) + 4 * r₂ / (r₁ - r₂) * (r₁ - z) = 4 * z := by
    field_simp; ring
  have e3 : (1 : ℂ) / (c + (z + z⁻¹) / 2 / 2) = 4 * z / (z ^ 2 + 4 * c * z + 1) := by
    rw [div_eq_div_iff hden hDne]
    field_simp
    ring
  rw [e1, e2, hD, e3]


/-- the trace of `A⁻¹` as a sum over the complex eigenvalues of `Q` -/
theorem trace_A_inv {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (c : ℝ)
    (hc : 1 / 2 < c) :
    trace ((c • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 4 : ℝ) • (Q + Qᵀ))⁻¹) =
      ((charpoly (Q.map (algebraMap ℝ ℂ))).roots.map fun z => 1 / (c + z.re / 2)).sum := by
  set s := √(4 * c ^ 2 - 1) with hs
  have h4 : 0 < 4 * c ^ 2 - 1 := by nlinarith
  have hs2 : s ^ 2 = 4 * c ^ 2 - 1 := Real.sq_sqrt h4.le
  have hspos : 0 < s := Real.sqrt_pos.2 h4
  set r₁ := -2 * c + s with hr₁
  set r₂ := -2 * c - s with hr₂
  have hsum : r₁ + r₂ = -4 * c := by rw [hr₁, hr₂]; ring
  have hprod : r₁ * r₂ = 1 := by rw [hr₁, hr₂]; nlinarith
  have hne : r₁ ≠ r₂ := by rw [hr₁, hr₂]; intro h; linarith
  have hs_lt : s < 2 * c := by nlinarith
  have hs_gt : 2 * c - 1 < s := by nlinarith
  have hr1a : -1 < r₁ := by rw [hr₁]; linarith
  have hr1b : r₁ < 1 := by rw [hr₁]; linarith
  have hr2 : r₂ < -1 := by rw [hr₂]; linarith
  have h1 : (charpoly Q).eval r₁ ≠ 0 := charpoly_eval_ne Q hQ r₁ (by nlinarith)
  have h2 : (charpoly Q).eval r₂ ≠ 0 := charpoly_eval_ne Q hQ r₂ (by nlinarith)
  rw [AQ_inv_partial Q hQ c r₁ r₂ hsum hprod hne h1 h2, trace_add, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  apply Complex.ofReal_injective
  push_cast
  rw [trace_resolvent Q r₁ h1, trace_resolvent Q r₂ h2]
  rw [show ((((charpoly (Q.map (algebraMap ℝ ℂ))).roots.map fun z => 1 / (c + z.re / 2)).sum : ℝ)
      : ℂ) = (((charpoly (Q.map (algebraMap ℝ ℂ))).roots.map fun z =>
        ((1 / (c + z.re / 2) : ℝ) : ℂ))).sum by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]; rfl]
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  congr 1
  refine Multiset.map_congr rfl fun z hz => ?_
  have hnorm := root_norm_eq_one Q hQ z hz
  have hd1 : (r₁ : ℂ) - z ≠ 0 := by
    intro h
    have : z = r₁ := (sub_eq_zero.1 h).symm
    rw [this, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have := abs_lt.2 ⟨hr1a, hr1b⟩
    linarith
  have hd2 : (r₂ : ℂ) - z ≠ 0 := by
    intro h
    have : z = r₂ := (sub_eq_zero.1 h).symm
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hnorm
    linarith
  have hpos : 0 < c + z.re / 2 := by
    have := Complex.abs_re_le_norm z
    rw [hnorm] at this
    have := (abs_le.1 this).1
    linarith
  have := scalar_identity c r₁ r₂ hsum hprod hne z hnorm hd1 hd2 hpos
  push_cast at this
  simpa using this

end L47Aux

namespace L47Aux

open FourierRankQLB

lemma orth_tq {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp Q.2
  exact h

lemma eig_norm {d : ℕ} (Q : Od d) (z : ℂ) (hz : z ∈ eigenvaluesC Q) : ‖z‖ = 1 :=
  root_norm_eq_one _ (orth_tq Q) z hz

lemma roots_conj {d : ℕ} (Q : Od d) :
    (eigenvaluesC Q).map (starRingEnd ℂ) = eigenvaluesC Q := by
  unfold eigenvaluesC
  set p := ((Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ)).charpoly with hp
  have hpc : p.map (starRingEnd ℂ) = p := by
    have hm : ((Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
        (Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.map_apply, Complex.conj_ofReal]
    rw [hp, ← charpoly_map, hm]
  have h := roots_map_of_injective_of_card_eq_natDegree (p := p) (f := starRingEnd ℂ)
    (RingHom.injective _) IsAlgClosed.card_roots_eq_natDegree
  rw [hpc] at h
  exact h

lemma filter_neg_eq {d : ℕ} (Q : Od d) :
    (eigenvaluesC Q).filter (fun z => z.im < 0) =
      ((eigenvaluesC Q).filter (fun z => 0 < z.im)).map (starRingEnd ℂ) := by
  conv_lhs => rw [← roots_conj Q]
  rw [Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro z _
  simp [Complex.conj_im]

lemma angleCount_full {d : ℕ} (Q : Od d) :
    angleCount Q (Set.Icc 0 Real.pi) =
      Multiset.card ((eigenvaluesC Q).filter (fun z => 0 < z.im)) := by
  have hall : ∀ θ ∈ eigenangles Q, θ ∈ Set.Icc 0 Real.pi := by
    intro θ hθ
    unfold eigenangles at hθ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hθ
    have hz' := (Multiset.mem_filter.1 hz).2
    exact ⟨(Complex.arg_nonneg_iff.2 hz'.le), Complex.arg_le_pi z⟩
  unfold angleCount
  rw [(@Multiset.filter_eq_self ℝ (fun θ => θ ∈ Set.Icc 0 Real.pi)
    (fun θ => Classical.propDecidable _) (eigenangles Q)).mpr hall]
  unfold eigenangles
  rw [Multiset.card_map]

lemma card_eig {d : ℕ} (Q : Od d) : Multiset.card (eigenvaluesC Q) = d := by
  unfold eigenvaluesC
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma no_real_roots {d : ℕ} (Q : Od d) (h : angleCount Q (Set.Icc 0 Real.pi) * 2 = d) :
    ∀ z ∈ eigenvaluesC Q, z.im ≠ 0 := by
  rw [angleCount_full] at h
  set R := eigenvaluesC Q with hR
  have h1 := Multiset.filter_add_not (fun z : ℂ => 0 < z.im) R
  have h2 := Multiset.filter_add_not (fun z : ℂ => z.im < 0) (R.filter fun z => ¬ 0 < z.im)
  have h3 : (R.filter fun z => ¬ 0 < z.im).filter (fun z => z.im < 0) = R.filter (fun z => z.im < 0) := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro z _
    constructor
    · intro hz; exact hz.1
    · intro hz; exact ⟨hz, by linarith⟩
  have h4 : Multiset.card (R.filter (fun z => z.im < 0)) = Multiset.card (R.filter (fun z => 0 < z.im)) := by
    rw [hR, filter_neg_eq, Multiset.card_map]
  have hcard := card_eig Q
  rw [← hR] at hcard
  have h5 : Multiset.card ((R.filter fun z => ¬ 0 < z.im).filter fun z => ¬ z.im < 0) = 0 := by
    have e1 := congrArg Multiset.card h1
    have e2 := congrArg Multiset.card h2
    rw [Multiset.card_add] at e1 e2
    rw [h3] at e2
    omega
  intro z hz hz0
  have : z ∈ (R.filter fun z => ¬ 0 < z.im).filter fun z => ¬ z.im < 0 := by
    simp only [Multiset.mem_filter]
    exact ⟨⟨hz, by linarith⟩, by linarith⟩
  rw [Multiset.card_eq_zero] at h5
  rw [h5] at this
  exact absurd this (Multiset.notMem_zero _)

lemma pairing {d : ℕ} (Q : Od d) (hreal : ∀ z ∈ eigenvaluesC Q, z.im ≠ 0) (f : ℝ → ℝ) :
    ((eigenvaluesC Q).map fun z => f z.re).sum =
      2 * ((eigenangles Q).map fun θ => f (Real.cos θ)).sum := by
  set R := eigenvaluesC Q with hR
  have h1 := Multiset.filter_add_not (fun z : ℂ => 0 < z.im) R
  have h2 : (R.filter fun z => ¬ 0 < z.im) = R.filter (fun z => z.im < 0) := by
    apply Multiset.filter_congr
    intro z hz
    have := hreal z hz
    constructor
    · intro h; exact lt_of_le_of_ne (not_lt.1 h) this
    · intro h; exact not_lt.2 h.le
  rw [h2, hR, filter_neg_eq, ← hR] at h1
  conv_lhs => rw [← h1]
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  have e : ((R.filter fun z => 0 < z.im).map ((fun z : ℂ => f z.re) ∘ starRingEnd ℂ)) =
      (R.filter fun z => 0 < z.im).map (fun z : ℂ => f z.re) := by
    apply Multiset.map_congr rfl
    intro z _
    simp [Complex.conj_re]
  rw [e, ← two_mul]
  congr 1
  unfold eigenangles
  rw [← hR, Multiset.map_map]
  apply congrArg
  apply Multiset.map_congr rfl
  intro z hz
  have hzR := (Multiset.mem_filter.1 hz).1
  have hn := eig_norm Q z hzR
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
  simp only [Function.comp_apply]
  rw [Complex.cos_arg hz0, hn, div_one]

end L47Aux

section IntSec
open Real

namespace L47Int

lemma deriv_H (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    HasDerivAt (fun θ => 4 * ρ / (1 - ρ ^ 2) * (θ - 2 * arctan (ρ * sin θ / (1 + ρ * cos θ))))
      (4 * ρ / (1 + ρ ^ 2 + 2 * ρ * cos θ)) θ := by
  have hden : 1 + ρ * cos θ ≠ 0 := by
    have := neg_one_le_cos θ
    nlinarith
  have hden2 : 0 < 1 + ρ * cos θ := by
    have := neg_one_le_cos θ
    nlinarith
  have h1 : HasDerivAt (fun θ => ρ * sin θ) (ρ * cos θ) θ := (hasDerivAt_sin θ).const_mul ρ
  have h2 : HasDerivAt (fun θ => 1 + ρ * cos θ) (ρ * -sin θ) θ :=
    ((hasDerivAt_cos θ).const_mul ρ).const_add 1
  have h3 := (h1.div h2 hden).arctan
  have h4 := ((hasDerivAt_id θ).sub (h3.const_mul 2)).const_mul (4 * ρ / (1 - ρ ^ 2))
  refine h4.congr_deriv ?_
  have hq : 0 < 1 + ρ ^ 2 + 2 * ρ * cos θ := by nlinarith [neg_one_le_cos θ]
  have hρ2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have e2 : ρ * cos θ * (1 + ρ * cos θ) - ρ * sin θ * (ρ * -sin θ) = ρ * cos θ + ρ ^ 2 := by
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq θ
  have e3 : 1 + (ρ * sin θ / (1 + ρ * cos θ)) ^ 2 =
      (1 + ρ ^ 2 + 2 * ρ * cos θ) / (1 + ρ * cos θ) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hden), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hden)]
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq θ
  have hqne : 1 + ρ ^ 2 + 2 * ρ * cos θ ≠ 0 := hq.ne'
  have e4 : 1 / ((1 + ρ ^ 2 + 2 * ρ * cos θ) / (1 + ρ * cos θ) ^ 2) *
      ((ρ * cos θ + ρ ^ 2) / (1 + ρ * cos θ) ^ 2) =
      (ρ * cos θ + ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * cos θ) := by
    rw [one_div_div, div_mul_div_comm, mul_comm ((1 + ρ * cos θ) ^ 2) _,
      mul_div_mul_right _ _ (pow_ne_zero 2 hden)]
  have e5 : 1 - 2 * ((ρ * cos θ + ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * cos θ)) =
      (1 - ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * cos θ) := by
    have h2 : 2 * ((ρ * cos θ + ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * cos θ)) =
        (2 * ρ * cos θ + 2 * ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * cos θ) := by ring
    rw [h2, eq_div_iff hqne, sub_mul, div_mul_cancel₀ _ hqne]; ring
  simp only [Pi.div_apply]
  rw [e2, e3, e4, e5, div_mul_div_comm, mul_comm (1 - ρ ^ 2) _, mul_div_mul_right _ _ hρ2]

lemma integral_F (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..π, 4 * ρ / (1 + ρ ^ 2 + 2 * ρ * cos θ) = π * (4 * ρ / (1 - ρ ^ 2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => deriv_H ρ hρ0 hρ1 θ)]
  · simp [sin_pi, sin_zero]
    ring
  · apply Continuous.intervalIntegrable
    have : ∀ θ, 1 + ρ ^ 2 + 2 * ρ * cos θ ≠ 0 := fun θ => by nlinarith [neg_one_le_cos θ]
    exact continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos)) this

/-- the integrand `F(θ) = 4ρ/(1+ρ²+2ρ cos θ)` -/
noncomputable def Fr (ρ θ : ℝ) : ℝ := 4 * ρ / (1 + ρ ^ 2 + 2 * ρ * cos θ)

lemma Fr_pos (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (θ : ℝ) : 0 < Fr ρ θ := by
  unfold Fr
  have : 0 < 1 + ρ ^ 2 + 2 * ρ * cos θ := by nlinarith [neg_one_le_cos θ]
  positivity

lemma Fr_mono (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h2 : θ₂ ≤ π) : Fr ρ θ₁ ≤ Fr ρ θ₂ := by
  unfold Fr
  have hc : cos θ₂ ≤ cos θ₁ := cos_le_cos_of_nonneg_of_le_pi h0 h2 h12
  have d1 : 0 < 1 + ρ ^ 2 + 2 * ρ * cos θ₁ := by nlinarith [neg_one_le_cos θ₁]
  have d2 : 0 < 1 + ρ ^ 2 + 2 * ρ * cos θ₂ := by nlinarith [neg_one_le_cos θ₂]
  apply div_le_div_of_nonneg_left (by positivity) d2
  nlinarith

lemma Fr_cont (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Continuous (Fr ρ) := by
  unfold Fr
  have : ∀ θ, 1 + ρ ^ 2 + 2 * ρ * cos θ ≠ 0 := fun θ => by nlinarith [neg_one_le_cos θ]
  exact continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos)) this

/-- upper Riemann sums of the increasing function `F` -/
lemma riemann_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (K : ℕ) (hK : 1 ≤ K) :
    π / K * ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * π / K) ≤
      (∫ θ in (0 : ℝ)..π, Fr ρ θ) + π / K * (Fr ρ π - Fr ρ 0) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set t : ℕ → ℝ := fun k => k * π / K with ht
  have ht0 : t 0 = 0 := by simp [ht]
  have htK : t K = π := by simp only [ht]; field_simp
  have hint : ∀ k < K, IntervalIntegrable (Fr ρ) MeasureTheory.volume (t k) (t (k + 1)) :=
    fun k _ => (Fr_cont ρ hρ0 hρ1).intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ht0, htK] at hsum
  -- lower sum ≤ integral
  have hlow : π / K * ∑ k ∈ Finset.range K, Fr ρ (t k) ≤ ∫ θ in (0 : ℝ)..π, Fr ρ θ := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k < K := Finset.mem_range.1 hk
    have hle : t k ≤ t (k + 1) := by
      simp only [ht]; push_cast
      apply div_le_div_of_nonneg_right _ hKpos.le
      nlinarith [Real.pi_pos]
    have hlen : t (k + 1) - t k = π / K := by simp only [ht]; push_cast; field_simp; ring
    have hconst : ∫ _ in t k..t (k + 1), Fr ρ (t k) = π / K * Fr ρ (t k) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
      ((Fr_cont ρ hρ0 hρ1).intervalIntegrable _ _)
    intro x hx
    have h0 : 0 ≤ t k := by simp only [ht]; positivity
    have hxπ : x ≤ π := by
      have : t (k + 1) ≤ π := by
        simp only [ht]; push_cast
        rw [div_le_iff₀ hKpos]
        have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk'
        nlinarith [Real.pi_pos]
      linarith [hx.2]
    exact Fr_mono ρ hρ0 hρ1 h0 hx.1 hxπ
  -- upper sum = lower sum + telescoping
  have htel : ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * π / K) =
      ∑ k ∈ Finset.range K, Fr ρ (t k) + (Fr ρ π - Fr ρ 0) := by
    have e1 : ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * π / K) =
        ∑ k ∈ Finset.range K, Fr ρ (t (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ht]; push_cast; rfl
    have e2 : ∑ k ∈ Finset.range (K + 1), Fr ρ (t k) =
        ∑ k ∈ Finset.range K, Fr ρ (t (k + 1)) + Fr ρ (t 0) := Finset.sum_range_succ' _ _
    have e3 : ∑ k ∈ Finset.range (K + 1), Fr ρ (t k) =
        ∑ k ∈ Finset.range K, Fr ρ (t k) + Fr ρ (t K) := Finset.sum_range_succ _ _
    rw [ht0] at e2
    rw [htK] at e3
    rw [e1]
    linarith
  rw [htel, mul_add]
  linarith

end L47Int

end IntSec

namespace L47Aux

open FourierRankQLB L47Int

lemma eigenangles_mem {d : ℕ} (Q : Od d) : ∀ θ ∈ eigenangles Q, θ ∈ Set.Ioo 0 Real.pi := by
  intro θ hθ
  unfold eigenangles at hθ
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hθ
  have hz' := (Multiset.mem_filter.1 hz).2
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) ?_, Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')⟩
  intro h
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  linarith

lemma msum_finset_swap (E : Multiset ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    (E.map fun θ => ∑ k ∈ s, f k θ).sum = ∑ k ∈ s, (E.map (f k)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih => simp [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]

lemma msum_ind (E : Multiset ℝ) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    (E.map fun θ => if θ ∈ J then (1 : ℝ) else 0).sum = ((E.filter fun θ => θ ∈ J).card : ℝ) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    split_ifs with h
    · simp [Multiset.card_cons]; ring
    · simp

lemma step_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (E : Multiset ℝ)
    (hE : ∀ θ ∈ E, θ ∈ Set.Ioo 0 Real.pi) (K : ℕ) (hK : 1 ≤ K) :
    (E.map (Fr ρ)).sum ≤ ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) *
      ((E.filter fun θ => θ ∈ Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K)).card : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hpt : ∀ θ ∈ E, Fr ρ θ ≤ ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) *
      (if θ ∈ Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K) then (1 : ℝ) else 0) := by
    intro θ hθ
    obtain ⟨h0, hπ⟩ := hE θ hθ
    set x := θ * K / Real.pi with hx
    have hxpos : 0 < x := by positivity
    have hxK : x < K := by
      rw [hx, div_lt_iff₀ Real.pi_pos]; nlinarith
    set m := ⌈x⌉₊ with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [hm, Nat.ceil_eq_zero] at h; linarith)
    have hmK : m ≤ K := Nat.ceil_le.2 hxK.le
    have hlt : ((m - 1 : ℕ) : ℝ) < x := by
      have : m - 1 < m := by omega
      exact Nat.lt_ceil.1 (by rw [← hm]; exact this)
    have hle : x ≤ m := Nat.le_ceil x
    have hmem : m - 1 ∈ Finset.range K := Finset.mem_range.2 (by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub hm1]; push_cast; ring
    have hin : θ ∈ Set.Ioc (((m - 1 : ℕ) : ℝ) * Real.pi / K) ((((m - 1 : ℕ) : ℝ) + 1) * Real.pi / K) := by
      rw [hcast]
      constructor
      · rw [div_lt_iff₀ hKpos]
        have := (lt_div_iff₀ Real.pi_pos).1 (show ((m - 1 : ℕ) : ℝ) < θ * K / Real.pi from hlt)
        linarith
      · rw [le_div_iff₀ hKpos]
        have := (div_le_iff₀ Real.pi_pos).1 (show θ * K / Real.pi ≤ m from hle)
        linarith
    have hterm_nonneg : ∀ k ∈ Finset.range K, 0 ≤ Fr ρ ((k + 1) * Real.pi / K) *
        (if θ ∈ Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K) then (1 : ℝ) else 0) := by
      intro k _
      apply mul_nonneg (Fr_pos ρ hρ0 hρ1 _).le
      split_ifs <;> norm_num
    calc Fr ρ θ ≤ Fr ρ ((((m - 1 : ℕ) : ℝ) + 1) * Real.pi / K) := by
          apply Fr_mono ρ hρ0 hρ1 h0.le hin.2
          rw [hcast, div_le_iff₀ hKpos]
          have : (m : ℝ) ≤ K := by exact_mod_cast hmK
          nlinarith [Real.pi_pos]
      _ = Fr ρ ((((m - 1 : ℕ) : ℝ) + 1) * Real.pi / K) *
          (if θ ∈ Set.Ioc (((m - 1 : ℕ) : ℝ) * Real.pi / K) ((((m - 1 : ℕ) : ℝ) + 1) * Real.pi / K)
            then (1 : ℝ) else 0) := by rw [if_pos hin, mul_one]
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => Fr ρ ((k + 1) * Real.pi / K) *
          (if θ ∈ Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K) then (1 : ℝ) else 0))
          hterm_nonneg hmem
  calc (E.map (Fr ρ)).sum ≤ (E.map fun θ => ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) *
        (if θ ∈ Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K) then (1 : ℝ) else 0)).sum :=
        Multiset.sum_map_le_sum_map _ _ hpt
    _ = _ := by
        rw [msum_finset_swap]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Multiset.sum_map_mul_left, msum_ind]


lemma card_filter_eq_angleCount {d : ℕ} (Q : Od d) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    ((eigenangles Q).filter fun θ => θ ∈ J).card = angleCount Q J := by
  unfold angleCount
  convert rfl

lemma int_bound {d N : ℕ} (μ : MeasureTheory.Measure (Od d)) [MeasureTheory.IsProbabilityMeasure μ]
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcnt : ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc 0 Real.pi →
      ∫ Q, (angleCount Q J : ℝ) ∂μ ≤ (2 * N : ℕ) * MeasureTheory.volume.real J / Real.pi)
    (hint : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi →
      MeasureTheory.Integrable (fun Q => (angleCount Q (Set.Ioc a b) : ℝ)) μ)
    (g : Od d → ℝ) (hg : MeasureTheory.Integrable g μ)
    (hgE : ∀ᵐ Q ∂μ, g Q = ((eigenangles Q).map (Fr ρ)).sum) :
    ∫ Q, g Q ∂μ ≤ (2 * N / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Fr ρ θ := by
  have key : ∀ K : ℕ, 1 ≤ K → ∫ Q, g Q ∂μ ≤ (2 * N / Real.pi) *
      ((∫ θ in (0 : ℝ)..Real.pi, Fr ρ θ) + Real.pi / K * (Fr ρ Real.pi - Fr ρ 0)) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    set J : ℕ → Set ℝ := fun k => Set.Ioc (k * Real.pi / K) ((k + 1) * Real.pi / K) with hJ
    have hJsub : ∀ k ∈ Finset.range K, J k ⊆ Set.Icc 0 Real.pi := by
      intro k hk x hx
      have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
      refine ⟨le_trans (by positivity) hx.1.le, le_trans hx.2 ?_⟩
      rw [div_le_iff₀ hKpos]; nlinarith [Real.pi_pos]
    have hJint : ∀ k ∈ Finset.range K,
        MeasureTheory.Integrable (fun Q => (angleCount Q (J k) : ℝ)) μ := by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
      apply hint
      · positivity
      · apply div_lt_div_of_pos_right _ hKpos; nlinarith [Real.pi_pos]
      · rw [div_le_iff₀ hKpos]; nlinarith [Real.pi_pos]
    have hvol : ∀ k, MeasureTheory.volume.real (J k) = Real.pi / K := by
      intro k
      simp only [hJ]
      rw [MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
      · field_simp; ring
      · rw [sub_nonneg]; apply div_le_div_of_nonneg_right _ hKpos.le; nlinarith [Real.pi_pos]
    have hae : ∀ᵐ Q ∂μ, g Q ≤ ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) *
        (angleCount Q (J k) : ℝ) := by
      filter_upwards [hgE] with Q hQ
      rw [hQ]
      have := step_bound ρ hρ0 hρ1 (eigenangles Q) (eigenangles_mem Q) K hK
      refine this.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [card_filter_eq_angleCount]
    have hsumint : MeasureTheory.Integrable (fun Q => ∑ k ∈ Finset.range K,
        Fr ρ ((k + 1) * Real.pi / K) * (angleCount Q (J k) : ℝ)) μ :=
      MeasureTheory.integrable_finsetSum _ fun k hk => (hJint k hk).const_mul _
    have h1 := MeasureTheory.integral_mono_ae hg hsumint hae
    rw [MeasureTheory.integral_finsetSum _ fun k hk => (hJint k hk).const_mul _] at h1
    have h2 : ∑ k ∈ Finset.range K, ∫ Q, Fr ρ ((k + 1) * Real.pi / K) * (angleCount Q (J k) : ℝ) ∂μ
        ≤ ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) * ((2 * N : ℕ) * (Real.pi / K) / Real.pi) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [MeasureTheory.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Fr_pos ρ hρ0 hρ1 _).le
      have := hcnt (J k) measurableSet_Ioc (hJsub k hk)
      rwa [hvol] at this
    have h3 := riemann_bound ρ hρ0 hρ1 K hK
    have e : ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K) * ((2 * N : ℕ) * (Real.pi / K) / Real.pi)
        = (2 * N / Real.pi) * (Real.pi / K * ∑ k ∈ Finset.range K, Fr ρ ((k + 1) * Real.pi / K)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      field_simp
    have hNnn : 0 ≤ 2 * (N : ℝ) / Real.pi := by positivity
    calc ∫ Q, g Q ∂μ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hNnn
  by_contra hcon
  push Not at hcon
  set δ := ∫ Q, g Q ∂μ - (2 * N / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Fr ρ θ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set C := (2 * N / Real.pi) * (Real.pi * (Fr ρ Real.pi - Fr ρ 0)) with hC
  obtain ⟨K, hK⟩ := exists_nat_gt (C / δ)
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ C := by
      rw [hC]
      have := Fr_mono ρ hρ0 hρ1 (le_refl 0) Real.pi_pos.le (le_refl _)
      have : 0 ≤ Fr ρ Real.pi - Fr ρ 0 := by linarith
      positivity
    have : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg this hδpos.le) hK
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have h := key K hK1
  have : (2 * N / Real.pi) * (Real.pi / K * (Fr ρ Real.pi - Fr ρ 0)) = C / K := by
    rw [hC]; field_simp
  have hCK : C / K < δ := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hδpos] at hK
    linarith
  rw [mul_add, this] at h
  linarith

end L47Aux

namespace L48Copy

open FourierRankQLB MeasureTheory ProbabilityTheory Filter Finset Matrix

/-! ### Haar measure of the two components -/

lemma det_cases {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 ∨ (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  have := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.mp this

/-- the diagonal reflection `diag(-1, 1, …, 1)` -/
noncomputable def reflM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

lemma reflM_mem (d : ℕ) : reflM d ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  unfold reflM
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

lemma reflM_det {d : ℕ} (hd : 1 ≤ d) : (reflM d).det = -1 := by
  unfold reflM
  rw [Matrix.det_diagonal]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
  rw [Finset.prod_eq_one]
  · simp
  · intro i hi
    have : i.val ≠ 0 := by
      intro h; apply (Finset.mem_erase.1 hi).1; exact Fin.ext h
    simp [this]

lemma haar_half {d : ℕ} (hd : 1 ≤ d) :
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 ∧
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = 1 / 2 := by
  set R : Od d := ⟨reflM d, reflM_mem d⟩
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hm2 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hmul : Measurable fun Q : Od d => R * Q := (continuous_const_mul R).measurable
  have hpre : (fun Q : Od d => R * Q) ⁻¹' {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : ((R * Q : Od d) : Matrix (Fin d) (Fin d) ℝ) = reflM d * (Q : Matrix (Fin d) (Fin d) ℝ) :=
      rfl
    rw [this, Matrix.det_mul, reflM_det hd]
    constructor <;> intro h <;> linarith
  have heq : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} =
      haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} := by
    rw [← hpre, ← Measure.map_apply hmul hm1, map_mul_left_eq_self]
  have hunion : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ∪
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = Set.univ := by
    ext Q; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact det_cases Q
  have hdisj : Disjoint {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    rw [Set.disjoint_left]; intro Q h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; norm_num at h2
  have htot := measure_union hdisj hm2 (μ := haarO d)
  rw [hunion, measure_univ, heq] at htot
  have h2 : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 := by
    have hne : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hne (by simp)]
    have := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at this
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  exact ⟨h2, heq.trans h2⟩

lemma integral_split {d : ℕ} (hd : 1 ≤ d) (f : Od d → ℝ) (hf : Integrable f (haarO d)) :
    ∫ Q, f Q ∂haarO d = (1 / 2) * ∫ Q, f Q ∂muPlus d + (1 / 2) * ∫ Q, f Q ∂muMinus d := by
  obtain ⟨h1, h2⟩ := haar_half hd
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hcompl : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}ᶜ =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases det_cases Q with h | h <;> rw [h] <;> norm_num
  have e1 : ∫ Q, f Q ∂muPlus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1},
      f Q ∂haarO d := by
    unfold muPlus
    rw [ProbabilityTheory.cond, integral_smul_measure, h1]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have e2 : ∫ Q, f Q ∂muMinus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1},
      f Q ∂haarO d := by
    unfold muMinus
    rw [ProbabilityTheory.cond, integral_smul_measure, h2]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [e1, e2, ← hcompl, ← integral_add_compl hm1 hf]
  ring

/-! ### Bounds on the statistic `Z` -/

lemma ad_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ad d := by
  unfold ad gd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hα : 0 < alpha / d := by unfold alpha; positivity
  have hα2 : alpha / d ≤ Real.pi := by
    unfold alpha
    rw [div_le_iff₀ hdpos]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hα2 hα
  rw [Real.cos_zero] at this
  linarith

lemma dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma orth_dot {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = x ⬝ᵥ x := by
  have hQ : star (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp Q.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
    Matrix.vecMul_one]

lemma AQ_mulVec {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    x ⬝ᵥ (AQ Q *ᵥ x) = (1 / 2 + 2 * gd d) * (x ⬝ᵥ x) +
      (1 / 2) * (x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) := by
  unfold AQ
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add]
  have : x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x) =
      x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [this, smul_eq_mul, smul_eq_mul]
  ring

lemma AQ_quad_ge {d : ℕ} (Q : Od d) (x : Fin d → ℝ) : ad d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (AQ Q *ᵥ x) := by
  rw [AQ_mulVec]
  have h0 := dot_self_nonneg (x + (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, orth_dot,
    dotProduct_comm ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) x] at h0
  unfold ad
  nlinarith

lemma AQ_det_ne {d : ℕ} (hd : 2 ≤ d) (Q : Od d) : (AQ Q).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := AQ_quad_ge Q v
  rw [hAv, dotProduct_zero] at h1
  have h2 : v ⬝ᵥ v = 0 := by
    have := ad_pos hd
    have h3 := dot_self_nonneg v
    nlinarith
  exact hv (dotProduct_self_eq_zero.1 h2)

lemma quad_inv_le {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (v : Fin d → ℝ) :
    v ⬝ᵥ ((AQ Q)⁻¹ *ᵥ v) ≤ (v ⬝ᵥ v) / ad d := by
  have ha := ad_pos hd
  set x := (AQ Q)⁻¹ *ᵥ v with hx
  have hAx : AQ Q *ᵥ x = v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit (AQ_det_ne hd Q)),
      Matrix.one_mulVec]
  have hs : v ⬝ᵥ x = x ⬝ᵥ (AQ Q *ᵥ x) := by rw [hAx, dotProduct_comm]
  have h1 := AQ_quad_ge Q x
  have h2 := dot_self_nonneg (ad d • x - v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm v x] at h2
  simp only [smul_eq_mul] at h2
  rw [dotProduct_comm x v] at h2
  have hs' : ad d * (x ⬝ᵥ x) ≤ v ⬝ᵥ x := hs ▸ h1
  have h3 : ad d * (ad d * (x ⬝ᵥ x)) ≤ ad d * (v ⬝ᵥ x) := mul_le_mul_of_nonneg_left hs' ha.le
  rw [le_div_iff₀ ha]
  linarith

lemma signObj_dot {d : ℕ} (hd : 1 ≤ d) (σ : SignVec d) : signObj σ ⬝ᵥ signObj σ = 1 := by
  unfold signObj dotProduct
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have : ∀ i, boolSign (σ i) / √(d : ℝ) * (boolSign (σ i) / √(d : ℝ)) = 1 / d := by
    intro i
    rw [div_mul_div_comm, Real.mul_self_sqrt hdpos.le]
    unfold boolSign
    split_ifs <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Zstat_nonneg {d : ℕ} (Q : Od d) (v : Fin d → ℝ) : 0 ≤ Zstat Q v := Real.sqrt_nonneg _

lemma Zstat_sq_le {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (σ : SignVec d) :
    Zstat Q (signObj σ) ^ 2 ≤ d := by
  have ha := ad_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have h1 := quad_inv_le hd Q (signObj σ)
  rw [signObj_dot (by omega)] at h1
  have h2 : ad d * d * (signObj σ ⬝ᵥ ((AQ Q)⁻¹ *ᵥ signObj σ)) ≤ d := by
    calc _ ≤ ad d * d * (1 / ad d) := by gcongr
      _ = d := by field_simp
  unfold Zstat
  have h3 := Real.sqrt_le_sqrt h2
  have h4 := Real.sqrt_nonneg (ad d * d * (signObj σ ⬝ᵥ ((AQ Q)⁻¹ *ᵥ signObj σ)))
  calc _ ≤ (√(d : ℝ)) ^ 2 := pow_le_pow_left₀ h4 h3 2
    _ = d := Real.sq_sqrt hdpos.le

lemma AQ_inv_cont {d : ℕ} (hd : 2 ≤ d) : Continuous fun Q : Od d => (AQ Q)⁻¹ := by
  have hA : Continuous fun Q : Od d => AQ Q := by
    unfold AQ
    have h1 : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ) +
        (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
      continuous_subtype_val.add continuous_subtype_val.matrix_transpose
    have h2 : Continuous fun Q : Od d => (1 / 4 : ℝ) • ((Q : Matrix (Fin d) (Fin d) ℝ) +
        (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) := (continuous_const_smul (1 / 4 : ℝ)).comp h1
    exact continuous_const.add h2
  rw [continuous_iff_continuousAt]
  intro Q
  refine (continuousAt_matrix_inv (AQ Q) ?_).comp hA.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (AQ_det_ne hd Q)

lemma Zstat_cont {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) : Continuous fun Q : Od d => Zstat Q v := by
  unfold Zstat
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_const.dotProduct ((AQ_inv_cont hd).matrix_mulVec continuous_const)))

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  memLp_one_iff_integrable.1 (MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x))

/-! ### Averages over sign vectors -/

lemma card_signVec (d : ℕ) : (Finset.univ : Finset (SignVec d)).card = 2 ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma signAvg_mono {d : ℕ} {f g : SignVec d → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    signAvg f ≤ signAvg g := by
  unfold signAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ) (by positivity)

lemma signAvg_const_mul {d : ℕ} (c : ℝ) (f : SignVec d → ℝ) :
    signAvg (fun σ => c * f σ) = c * signAvg f := by
  unfold signAvg; rw [← Finset.mul_sum]; ring

lemma signAvg_const {d : ℕ} (c : ℝ) : signAvg (fun _ : SignVec d => c) = c := by
  unfold signAvg
  rw [Finset.sum_const, card_signVec, nsmul_eq_mul]
  push_cast
  field_simp

lemma signAvg_one_sub_div {d : ℕ} (c : ℝ) (f : SignVec d → ℝ) :
    signAvg (fun σ => 1 - f σ / c) = 1 - signAvg f / c := by
  unfold signAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_signVec, ← Finset.sum_div, nsmul_eq_mul]
  push_cast
  field_simp

lemma signAvg_meas {d : ℕ} (F : Od d → SignVec d → ℝ) (hF : ∀ σ, Measurable fun Q => F Q σ) :
    Measurable fun Q => signAvg (F Q) := by
  unfold signAvg
  exact measurable_const.mul (Finset.measurable_sum _ fun σ _ => hF σ)

lemma signAvg_bdd {d : ℕ} (f : SignVec d → ℝ) (C : ℝ) (h : ∀ σ, |f σ| ≤ C) :
    |signAvg f| ≤ C := by
  rw [abs_le]
  constructor
  · have := signAvg_mono (f := fun _ => -C) (g := f) fun σ => (abs_le.1 (h σ)).1
    rwa [signAvg_const] at this
  · have := signAvg_mono (f := f) (g := fun _ => C) fun σ => (abs_le.1 (h σ)).2
    rwa [signAvg_const] at this


end L48Copy

namespace L47Aux

open FourierRankQLB L48Copy

lemma signAvg_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SignVec d → ℝ) :
    signAvg (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, signAvg (f i) := by
  unfold signAvg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- flip one sign -/
def flipAt {d : ℕ} (i : Fin d) : SignVec d ≃ SignVec d where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by ext k; by_cases h : k = i <;> simp [Function.update, h]
  right_inv σ := by ext k; by_cases h : k = i <;> simp [Function.update, h]

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  unfold boolSign; cases b <;> norm_num

lemma sign_pair {d : ℕ} (i j : Fin d) :
    signAvg (fun σ : SignVec d => boolSign (σ i) * boolSign (σ j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    simp only [boolSign_sq]
    exact signAvg_const 1
  · rw [if_neg hij]
    unfold signAvg
    have hflip : ∀ σ : SignVec d, boolSign ((flipAt i σ) i) * boolSign ((flipAt i σ) j) =
        -(boolSign (σ i) * boolSign (σ j)) := by
      intro σ
      simp only [flipAt, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne (Ne.symm hij)]
      unfold boolSign
      cases σ i <;> cases σ j <;> norm_num
    have hS : ∑ σ : SignVec d, boolSign (σ i) * boolSign (σ j) =
        -∑ σ : SignVec d, boolSign (σ i) * boolSign (σ j) := by
      conv_lhs => rw [← Equiv.sum_comp (flipAt i)]
      simp only [hflip, Finset.sum_neg_distrib]
    have : ∑ σ : SignVec d, boolSign (σ i) * boolSign (σ j) = 0 := by linarith
    rw [this, mul_zero]

lemma signAvg_quad {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    signAvg (fun σ => signObj σ ⬝ᵥ (M *ᵥ signObj σ)) = M.trace / d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : ∀ σ : SignVec d, signObj σ ⬝ᵥ (M *ᵥ signObj σ) =
      ∑ i, ∑ j, (M i j / d) * (boolSign (σ i) * boolSign (σ j)) := by
    intro σ
    simp only [signObj, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
    rw [Real.sq_sqrt hdpos.le]
    ring
  simp only [hexp]
  rw [signAvg_sum]
  simp only [signAvg_sum, signAvg_const_mul, sign_pair, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.trace, Finset.sum_div]
  rfl

lemma quad_inv_nonneg {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ ((AQ Q)⁻¹ *ᵥ v) := by
  have ha := ad_pos hd
  set x := (AQ Q)⁻¹ *ᵥ v with hx
  have hAx : AQ Q *ᵥ x = v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit (AQ_det_ne hd Q)),
      Matrix.one_mulVec]
  have hs : v ⬝ᵥ x = x ⬝ᵥ (AQ Q *ᵥ x) := by rw [hAx, dotProduct_comm]
  rw [hs]
  have h1 := AQ_quad_ge Q x
  have h2 := dot_self_nonneg x
  nlinarith

lemma signAvg_Z2 {d : ℕ} (hd : 2 ≤ d) (Q : Od d) :
    signAvg (fun σ => Zstat Q (signObj σ) ^ 2) = ad d * ((AQ Q)⁻¹).trace := by
  have ha := ad_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hZ : ∀ σ : SignVec d, Zstat Q (signObj σ) ^ 2 =
      ad d * d * (signObj σ ⬝ᵥ ((AQ Q)⁻¹ *ᵥ signObj σ)) := by
    intro σ
    unfold Zstat
    rw [Real.sq_sqrt]
    have := quad_inv_nonneg hd Q (signObj σ)
    positivity
  simp only [hZ]
  rw [signAvg_const_mul, signAvg_quad (by omega)]
  field_simp


open MeasureTheory L47Int

lemma rhoPlus_ge {N : ℕ} (θ : ℝ) : 1 / Real.pi ≤ rhoPlus N θ := by
  unfold rhoPlus
  have : 0 ≤ 2 / Real.pi * ∑ j ∈ Finset.Icc 1 (N - 1), Real.cos (j * θ) ^ 2 := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma rhoPlus_cont (N : ℕ) : Continuous (rhoPlus N) := by
  unfold rhoPlus
  fun_prop

lemma angleCount_int_plus {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ Real.pi) :
    Integrable (fun Q => (angleCount Q (Set.Ioc a b) : ℝ)) (muPlus (2 * N)) := by
  have h2 := (lemma_3_7 hN).2.1 (Set.Ioc a b) measurableSet_Ioc
    (fun x hx => ⟨le_trans ha hx.1.le, le_trans hx.2 hb⟩)
  apply Integrable.of_integral_ne_zero
  rw [h2]
  apply ne_of_gt
  have hge := setIntegral_ge_of_const_le (c := 1 / Real.pi) (μ := volume) (f := rhoPlus N)
    (measurableSet_Ioc (a := a) (b := b))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun x _ => rhoPlus_ge (N := N) x)
    ((rhoPlus_cont N).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hge
  have : 0 < (b - a) * (1 / Real.pi) := by
    apply mul_pos (by linarith); positivity
  linarith

theorem part_b {d : ℕ} (hd : 2 ≤ d) (hev : Even d) :
    ∫ Q, signAvg (fun σ => Zstat Q (signObj σ) ^ 2) ∂muPlus d ≤ 2 * d * √(ad d) / √(1 + ad d) := by
  obtain ⟨N, rfl⟩ := hev
  rw [← two_mul] at hd ⊢
  have hN : 1 ≤ N := by omega
  have ha := ad_pos hd
  set a := ad (2 * N) with ha_def
  set c : ℝ := 1 / 2 + 2 * gd (2 * N) with hc_def
  have hca : c = 1 / 2 + a := by rw [hc_def, ha_def]; unfold ad; ring
  have hc : 1 / 2 < c := by rw [hca]; linarith
  set s := √(4 * c ^ 2 - 1) with hs
  have h4 : 0 < 4 * c ^ 2 - 1 := by nlinarith
  have hs2 : s ^ 2 = 4 * c ^ 2 - 1 := Real.sq_sqrt h4.le
  have hspos : 0 < s := Real.sqrt_pos.2 h4
  set ρ := 2 * c - s with hρ
  have hs_lt : s < 2 * c := by nlinarith
  have hs_gt : 2 * c - 1 < s := by nlinarith
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρc : ρ ^ 2 - 4 * c * ρ + 1 = 0 := by rw [hρ]; nlinarith
  have hFr : ∀ θ : ℝ, 1 / (c + Real.cos θ / 2) = Fr ρ θ := by
    intro θ
    unfold Fr
    have hcos1 := Real.neg_one_le_cos θ
    have hcos2 := Real.cos_le_one θ
    have d1 : c + Real.cos θ / 2 ≠ 0 := by nlinarith
    have d2 : 1 + ρ ^ 2 + 2 * ρ * Real.cos θ ≠ 0 := by nlinarith
    rw [div_eq_div_iff d1 d2]
    linear_combination hρc
  -- the statistic and the trace
  have hAQ : ∀ Q : Od (2 * N), AQ Q = c • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) +
      (1 / 4 : ℝ) • ((Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) + (Q : Matrix _ _ ℝ)ᵀ) := by
    intro Q; rfl
  have htrace : ∀ Q : Od (2 * N), angleCount Q (Set.Icc 0 Real.pi) = N →
      ((AQ Q)⁻¹).trace = 2 * ((eigenangles Q).map (Fr ρ)).sum := by
    intro Q hQ
    rw [hAQ, trace_A_inv _ (orth_tq Q) c hc]
    have hnr := no_real_roots Q (by rw [hQ]; ring)
    have hp := pairing Q hnr (fun x => 1 / (c + x / 2))
    unfold eigenvaluesC at hp
    rw [hp]
    congr 2
    exact Multiset.map_congr rfl fun θ _ => hFr θ
  -- integrability
  have hZm : ∀ σ : SignVec (2 * N), Measurable fun Q : Od (2 * N) => Zstat Q (signObj σ) :=
    fun σ => (Zstat_cont hd _).measurable
  have hdetc : Continuous fun Q : Od (2 * N) => (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det :=
    continuous_subtype_val.matrix_det
  obtain ⟨hh1, _⟩ := haar_half (d := 2 * N) (by omega)
  have hPprob : IsProbabilityMeasure (muPlus (2 * N)) := by
    unfold muPlus; exact ProbabilityTheory.cond_isProbabilityMeasure (by rw [hh1]; norm_num)
  have hZ2int : Integrable (fun Q => signAvg (fun σ => Zstat Q (signObj σ) ^ 2)) (muPlus (2 * N)) :=
    integrable_of_bdd (signAvg_meas _ fun σ => (hZm σ).pow_const 2) (2 * N : ℕ) (fun Q =>
      signAvg_bdd _ (2 * N : ℕ) fun σ => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Zstat_sq_le hd Q σ)
  set g : Od (2 * N) → ℝ := fun Q => signAvg (fun σ => Zstat Q (signObj σ) ^ 2) / (2 * a) with hg
  have hgint : Integrable g (muPlus (2 * N)) := hZ2int.div_const _
  have hgE : ∀ᵐ Q ∂muPlus (2 * N), g Q = ((eigenangles Q).map (Fr ρ)).sum := by
    filter_upwards [(lemma_3_7 hN).1] with Q hQ
    rw [hg]
    simp only
    rw [signAvg_Z2 hd Q, htrace Q hQ, ← ha_def]
    field_simp
  have hbound := int_bound (muPlus (2 * N)) ρ hρ0 hρ1
    (fun J hJ hJs => ((lemma_3_7 hN).2.2.2.2.2.2.2 J hJ hJs).1)
    (fun a b ha hab hb => angleCount_int_plus hN a b ha hab hb) g hgint hgE
  have hintF : ∫ θ in (0 : ℝ)..Real.pi, Fr ρ θ = Real.pi * (4 * ρ / (1 - ρ ^ 2)) := by
    unfold Fr; exact integral_F ρ hρ0 hρ1
  rw [hintF] at hbound
  have hZ : ∫ Q, signAvg (fun σ => Zstat Q (signObj σ) ^ 2) ∂muPlus (2 * N) =
      2 * a * ∫ Q, g Q ∂muPlus (2 * N) := by
    rw [hg, integral_div]
    field_simp
  rw [hZ]
  -- the numeric identity
  have hsa : s = 2 * (√a * √(1 + a)) := by
    rw [hs, show 4 * c ^ 2 - 1 = 2 ^ 2 * (a * (1 + a)) by rw [hca]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul ha.le]
  have hρs : 1 - ρ ^ 2 = 2 * s * ρ := by rw [hρ]; nlinarith
  have hsqa : √a * √a = a := Real.mul_self_sqrt ha.le
  have hsqa1 : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  have hsqa0 : 0 < √a := Real.sqrt_pos.2 ha
  have key : 4 * ρ / (1 - ρ ^ 2) = 1 / (√a * √(1 + a)) := by
    rw [hρs, hsa]
    field_simp
    norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc 2 * a * ∫ Q, g Q ∂muPlus (2 * N) ≤ 2 * a * (2 * N / Real.pi * (Real.pi * (4 * ρ / (1 - ρ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * ((2 * N : ℕ) : ℝ) * √a / √(1 + a) := by
        rw [key]
        have e : 2 * a = 2 * (√a * √a) := by rw [hsqa]
        rw [e]
        push_cast
        field_simp


/-! ### Part (a): the reflection component -/

lemma neg_one_eigvec {d : ℕ} (Q : Od d) (hdet : (Q : Matrix (Fin d) (Fin d) ℝ).det = -1) :
    ∃ u : Fin d → ℝ, (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ u = -u ∧ ∑ i, u i ^ 2 = 1 := by
  have hQQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
    simpa [Matrix.star_eq_conjTranspose] using h
  have hdet0 : ((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det = 0 := by
    have e : (Q : Matrix (Fin d) (Fin d) ℝ) + 1 =
        (Q : Matrix (Fin d) (Fin d) ℝ) * (1 + (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) := by
      rw [Matrix.mul_add, Matrix.mul_one, hQQ]
    have e2 : (1 + (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) = ((Q : Matrix (Fin d) (Fin d) ℝ) + 1)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one, add_comm]
    have : ((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det =
        -((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det := by
      conv_lhs => rw [e]
      rw [Matrix.det_mul, hdet, e2, Matrix.det_transpose]; ring
    linarith
  obtain ⟨x, hx, hQx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hQx' : (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = -x := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hQx
    exact eq_neg_of_add_eq_zero_left hQx
  have hxx : 0 < x ⬝ᵥ x := by
    rcases (dot_self_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx
  refine ⟨(1 / √(x ⬝ᵥ x)) • x, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hQx', smul_neg]
  · have : ∑ i, ((1 / √(x ⬝ᵥ x)) • x) i ^ 2 = (1 / √(x ⬝ᵥ x)) ^ 2 * (x ⬝ᵥ x) := by
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct, mul_pow, Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, div_pow, one_pow, Real.sq_sqrt hxx.le, one_div, inv_mul_cancel₀ hxx.ne']

lemma AQ_symm {d : ℕ} (Q : Od d) : (AQ Q)ᵀ = AQ Q := by
  unfold AQ
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ)]

lemma Z2_ge {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (u : Fin d → ℝ)
    (hQu : (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ u = -u) (hu : ∑ i, u i ^ 2 = 1) (v : Fin d → ℝ) :
    (d : ℝ) * (u ⬝ᵥ v) ^ 2 ≤ Zstat Q v ^ 2 := by
  have ha := ad_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have huu : u ⬝ᵥ u = 1 := by rw [← hu]; simp [dotProduct, sq]
  -- `Qᵀ u = -u`
  have hQtu : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ u = -u := by
    have h1 : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, orth_tq Q, Matrix.one_mulVec]
    rw [hQu, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1
    rw [neg_neg] at h2
    exact h2
  -- `A u = a u`
  have hAu : AQ Q *ᵥ u = ad d • u := by
    unfold AQ
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, hQu, hQtu]
    unfold ad
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  set M := (AQ Q)⁻¹ with hM
  have hunit : IsUnit (AQ Q).det := Ne.isUnit (AQ_det_ne hd Q)
  have hMu : M *ᵥ u = (1 / ad d) • u := by
    have : M *ᵥ (AQ Q *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, hM, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hAu, Matrix.mulVec_smul] at this
    calc M *ᵥ u = (1 / ad d) • (ad d • (M *ᵥ u)) := by
          rw [smul_smul, one_div, inv_mul_cancel₀ ha.ne', one_smul]
      _ = (1 / ad d) • u := by rw [this]
  have hMsymm : Mᵀ = M := by rw [hM, Matrix.transpose_nonsing_inv, AQ_symm]
  set t := u ⬝ᵥ v with ht
  have huMv : u ⬝ᵥ (M *ᵥ v) = t / ad d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm, hMu, smul_dotProduct,
      smul_eq_mul, ← ht]
    ring
  have hvMu : v ⬝ᵥ (M *ᵥ u) = t / ad d := by
    rw [hMu, dotProduct_smul, smul_eq_mul, dotProduct_comm, ← ht]; ring
  have huMu : u ⬝ᵥ (M *ᵥ u) = 1 / ad d := by
    rw [hMu, dotProduct_smul, smul_eq_mul, huu, mul_one]
  have hy := quad_inv_nonneg hd Q (v - t • u)
  rw [← hM] at hy
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at hy
  rw [huMv, hvMu, huMu] at hy
  have hr : t ^ 2 / ad d ≤ v ⬝ᵥ (M *ᵥ v) := by
    have : v ⬝ᵥ (M *ᵥ v) - t ^ 2 / ad d = v ⬝ᵥ (M *ᵥ v) - t * (t / ad d) -
        (t * (t / ad d) - t * (t * (1 / ad d))) := by ring
    linarith
  unfold Zstat
  rw [Real.sq_sqrt (by have := quad_inv_nonneg hd Q v; rw [← hM] at this; positivity)]
  rw [← hM]
  have : (d : ℝ) * t ^ 2 = ad d * d * (t ^ 2 / ad d) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma signAvg_cs {d : ℕ} (f g : SignVec d → ℝ) :
    signAvg (fun σ => f σ * g σ) ^ 2 ≤ signAvg (fun σ => f σ ^ 2) * signAvg (fun σ => g σ ^ 2) := by
  unfold signAvg
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  show ((2 ^ d : ℝ)⁻¹ * ∑ σ, f σ * g σ) ^ 2 ≤
    ((2 ^ d : ℝ)⁻¹ * ∑ σ, f σ ^ 2) * ((2 ^ d : ℝ)⁻¹ * ∑ σ, g σ ^ 2)
  calc ((2 ^ d : ℝ)⁻¹ * ∑ σ, f σ * g σ) ^ 2
      = ((2 ^ d : ℝ)⁻¹) ^ 2 * (∑ σ, f σ * g σ) ^ 2 := by ring
    _ ≤ ((2 ^ d : ℝ)⁻¹) ^ 2 * ((∑ σ, f σ ^ 2) * ∑ σ, g σ ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((2 ^ d : ℝ)⁻¹ * ∑ σ, f σ ^ 2) * ((2 ^ d : ℝ)⁻¹ * ∑ σ, g σ ^ 2) := by ring

lemma pz_bound {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (hdet : (Q : Matrix (Fin d) (Fin d) ℝ).det = -1) :
    4 / 27 ≤ signAvg (fun σ => if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0) := by
  obtain ⟨u, hQu, hu⟩ := neg_one_eigvec Q hdet
  obtain ⟨hE1, hE2, hE3⟩ := lemma_4_6 u hu
  set X : SignVec d → ℝ := fun σ => (d : ℝ) * (u ⬝ᵥ signObj σ) ^ 2 with hX
  set I : SignVec d → ℝ := fun σ => if 1 / 3 ≤ X σ then (1 : ℝ) else 0 with hI
  have hXnn : ∀ σ, 0 ≤ X σ := fun σ => by simp only [hX]; positivity
  have hII : ∀ σ, I σ ≤ (if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0) := by
    intro σ
    simp only [hI]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exfalso
      apply h2
      have hZ := Z2_ge hd Q u hQu hu (signObj σ)
      have h3 : 1 / 3 ≤ Zstat Q (signObj σ) ^ 2 := le_trans h1 hZ
      have hZnn := Zstat_nonneg Q (signObj σ)
      rw [show (1 : ℝ) / √3 = √(1 / 3) by rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_one]]
      calc √(1 / 3) ≤ √(Zstat Q (signObj σ) ^ 2) := Real.sqrt_le_sqrt h3
        _ = Zstat Q (signObj σ) := Real.sqrt_sq hZnn
    · norm_num
    · exact le_refl _
  -- E[X · I] ≥ 2/3
  have hsplit : ∀ σ, X σ ≤ X σ * I σ + 1 / 3 := by
    intro σ
    simp only [hI]
    split_ifs with h
    · have := hXnn σ; linarith
    · push Not at h; linarith
  have hXI : 2 / 3 ≤ signAvg (fun σ => X σ * I σ) := by
    have h1 := signAvg_mono hsplit
    have e : signAvg (fun σ => X σ * I σ + 1 / 3) = signAvg (fun σ => X σ * I σ) + 1 / 3 := by
      unfold signAvg
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, card_signVec, nsmul_eq_mul]
      congr 1
      push_cast
      field_simp
    rw [e] at h1
    have : signAvg X = 1 := hE1
    linarith
  -- Cauchy–Schwarz
  have hcs := signAvg_cs X I
  have hI2 : (fun σ => I σ ^ 2) = I := by
    funext σ; simp only [hI]; split_ifs <;> norm_num
  rw [hI2] at hcs
  have hX2 : signAvg (fun σ => X σ ^ 2) ≤ 3 := by
    have : signAvg (fun σ => X σ ^ 2) = 3 - 2 * ∑ i, u i ^ 4 := hE2
    linarith
  have hInn : 0 ≤ signAvg I := by
    unfold signAvg
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun σ _ => by simp only [hI]; split_ifs <;> norm_num
  have hX2nn : 0 ≤ signAvg (fun σ => X σ ^ 2) := by
    unfold signAvg
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun σ _ => sq_nonneg _
  have h49 : (2 / 3 : ℝ) ^ 2 ≤ signAvg (fun σ => X σ * I σ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hXI 2
  have hfin : 4 / 27 ≤ signAvg I := by nlinarith
  exact hfin.trans (signAvg_mono hII)

theorem part_a {d : ℕ} (hd : 2 ≤ d) :
    4 / 27 ≤ ∫ Q, signAvg (fun σ => if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0)
      ∂muMinus d := by
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hset2 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  obtain ⟨_, hh2⟩ := haar_half (d := d) (by omega)
  have hMprob : IsProbabilityMeasure (muMinus d) := by
    unfold muMinus; exact ProbabilityTheory.cond_isProbabilityMeasure (by rw [hh2]; norm_num)
  have hZm : ∀ σ : SignVec d, Measurable fun Q : Od d => Zstat Q (signObj σ) := fun σ =>
    (Zstat_cont hd _).measurable
  have hm : ∀ σ, Measurable fun Q : Od d =>
      (if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0) := fun σ =>
    Measurable.ite (measurableSet_le measurable_const (hZm σ)) measurable_const measurable_const
  have hint : Integrable (fun Q => signAvg (fun σ =>
      if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0)) (muMinus d) :=
    integrable_of_bdd (signAvg_meas _ hm) 1 (fun Q => signAvg_bdd _ 1 fun σ => by
      split_ifs <;> norm_num)
  have hmem : ∀ᵐ Q ∂muMinus d, Q ∈ {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    unfold muMinus; exact ProbabilityTheory.ae_cond_mem hset2
  have hae : ∀ᵐ Q ∂muMinus d, (4 / 27 : ℝ) ≤ signAvg (fun σ =>
      if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0) := by
    filter_upwards [hmem] with Q hQ
    exact pz_bound hd Q hQ
  have := integral_mono_ae (integrable_const (4 / 27 : ℝ)) hint hae
  rwa [integral_const, probReal_univ, one_smul] at this


/-! ### Parts (c) and (d): numerics -/

lemma part_c {d : ℕ} (hd : 2 ≤ d) : 2 * d * √(ad d) / √(1 + ad d) ≤ √2 * alpha := by
  have ha := ad_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hα : 0 < alpha := by unfold alpha; positivity
  set x := alpha / d with hx
  have hxpos : 0 < x := by positivity
  have had : ad d = 1 - Real.cos x := by unfold ad gd; rw [hx]; ring
  have hle : ad d ≤ x ^ 2 / 2 := by
    rw [had]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hsq : √(ad d) ≤ x / √2 := by
    rw [show x / √2 = √(x ^ 2 / 2) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hxpos.le]]
    exact Real.sqrt_le_sqrt hle
  have h1 : 1 ≤ √(1 + ad d) := by
    have h11 : (1 : ℝ) ≤ 1 + ad d := by linarith
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + ad d) := Real.sqrt_le_sqrt h11
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pos : 0 < √2 := by positivity
  calc 2 * d * √(ad d) / √(1 + ad d) ≤ 2 * d * √(ad d) := div_le_self (by positivity) h1
    _ ≤ 2 * d * (x / √2) := by gcongr
    _ = √2 * alpha := by
        rw [hx]
        field_simp
        nlinarith [h2]

lemma part_d : √2 * alpha < 9 / 200 := by
  unfold alpha
  have h1 : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 := Real.pi_lt_d2
  have h3 : 0 < √2 := by positivity
  nlinarith [mul_pos h3 Real.pi_pos, Real.pi_pos]

end L47Aux

open MeasureTheory
open FourierRankQLB

/-- Lemma 4.7 (separation of the determinant components). Part (b) is proved from the
eigenangle statistics of `lemma_3_7` via the exact spectral identity
`tr A_Q⁻¹ = Σ_{λ ∈ spec Q} 1/(c + Re λ/2)` (Jacobi's formula + partial fractions), the
conjugate pairing of the eigenvalues, an upper Riemann-sum argument and the closed form
`∫₀^π dθ/(c + cos θ/2) = π/√(c² - 1/4)`; part (a) by Paley–Zygmund with `lemma_4_6`. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (hev : Even d) :
    4 / 27 ≤ ∫ Q, signAvg (fun σ => if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0)
      ∂muMinus d ∧
    ∫ Q, signAvg (fun σ => Zstat Q (signObj σ) ^ 2) ∂muPlus d
      ≤ 2 * d * √(ad d) / √(1 + ad d) ∧
    2 * d * √(ad d) / √(1 + ad d) ≤ √2 * alpha ∧
    √2 * alpha < 9 / 200 :=
  ⟨L47Aux.part_a hd, L47Aux.part_b hd hev, L47Aux.part_c hd, L47Aux.part_d⟩
