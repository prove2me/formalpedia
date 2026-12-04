-- Prove2me | solution 1 for LeJEPA.fisherInfo_ge_trace_inv
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T22:54:41.909555+00:00
-- url     : https://prove2.me/submissions/ae222f37-e342-443e-a63e-7f4a35ea2a3b

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

namespace LeJEPAAux

variable {K : ℕ} {p : (Fin K → ℝ) → ℝ}

/-- Real-valued Fisher integrand. -/
noncomputable def Qf (p : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) : ℝ :=
  if 0 < p x then (∑ i, partialDeriv p i x ^ 2) / p x else 0

theorem Qf_nonneg (hp : IsMeanZeroDensity p) (x : Fin K → ℝ) : 0 ≤ Qf p x := by
  unfold Qf
  split_ifs with h
  · exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) h.le
  · exact le_rfl

theorem fisherInfo_eq (p : (Fin K → ℝ) → ℝ) : fisherInfo p = ∫⁻ x, ENNReal.ofReal (Qf p x) := by
  unfold fisherInfo Qf
  refine lintegral_congr fun x => ?_
  split_ifs <;> simp

theorem cont_partial (hp : IsMeanZeroDensity p) (i : Fin K) : Continuous (partialDeriv p i) := by
  have : partialDeriv p i = fun x => fderiv ℝ p x (Pi.single i 1) := rfl
  rw [this]
  exact (hp.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem meas_Qf (hp : IsMeanZeroDensity p) : Measurable (Qf p) := by
  have : Qf p = fun x => if 0 < p x then (∑ i, partialDeriv p i x ^ 2) / p x else 0 := rfl
  rw [this]
  refine Measurable.ite (measurableSet_lt measurable_const hp.contDiff.continuous.measurable) ?_
    measurable_const
  exact (Finset.measurable_sum _ fun i _ => (cont_partial hp i).measurable.pow_const 2).div
    hp.contDiff.continuous.measurable

theorem grad_zero (hp : IsMeanZeroDensity p) {x : Fin K → ℝ} (hx : p x = 0) (i : Fin K) :
    partialDeriv p i x = 0 := by
  have hmin : IsLocalMin p x := Filter.Eventually.of_forall fun y => by rw [hx]; exact hp.nonneg y
  unfold partialDeriv
  rw [hmin.fderiv_eq_zero]
  simp

theorem int_p (hp : IsMeanZeroDensity p) : Integrable p := by
  by_contra h
  have := hp.integral_eq_one
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem int_xxp (hp : IsMeanZeroDensity p) (i j : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * x j * p x := by
  refine hp.integrable_sq.mono'
    ((by fun_prop : Continuous fun x : Fin K → ℝ => x i * x j).mul
      hp.contDiff.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]
  refine mul_le_mul_of_nonneg_right ?_ (hp.nonneg x)
  have h1 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]

theorem int_xp (hp : IsMeanZeroDensity p) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * p x := by
  refine ((int_p hp).add hp.integrable_sq).mono'
    ((continuous_apply i).mul hp.contDiff.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]
  have h1 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |x i| ≤ 1 + ∑ k, x k ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  have h3 := mul_le_mul_of_nonneg_right h2 (hp.nonneg x)
  simp only [Pi.add_apply]
  linarith

theorem bound_xg (hp : IsMeanZeroDensity p) (i j : Fin K) (x : Fin K → ℝ) :
    |x i * partialDeriv p j x| ≤ x i * x i * p x + Qf p x := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · rw [grad_zero hp h0.symm j]
    simp [Qf, ← h0]
  · have hQ : Qf p x * p x = ∑ k, partialDeriv p k x ^ 2 := by
      simp only [Qf, hpos, if_true]
      field_simp
    have hg : partialDeriv p j x ^ 2 ≤ Qf p x * p x := by
      rw [hQ]
      exact Finset.single_le_sum (f := fun k => partialDeriv p k x ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    have hQ0 := Qf_nonneg hp x
    rw [abs_mul, ← abs_mul_abs_self (x i)]
    rw [← sq_abs] at hg
    generalize |x i| = a at *
    generalize |partialDeriv p j x| = b at *
    have key : (2 * (a * b)) * p x ≤ (2 * (a * a * p x + Qf p x)) * p x := by
      nlinarith [sq_nonneg (a * p x - b), mul_nonneg (mul_nonneg (mul_self_nonneg a) hpos.le) hpos.le,
        mul_nonneg hQ0 hpos.le]
    have := le_of_mul_le_mul_right key hpos
    linarith

theorem int_xg (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p)) (i j : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * partialDeriv p j x :=
  ((int_xxp hp i i).add hQ).mono'
    ((continuous_apply i).mul (cont_partial hp j)).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using bound_xg hp i j x)

theorem ibp (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p)) (i j : Fin K) :
    ∫ x : Fin K → ℝ, x i * partialDeriv p j x = -(if i = j then (1 : ℝ) else 0) := by
  have hfd : ∀ x : Fin K → ℝ,
      fderiv ℝ (fun x : Fin K → ℝ => x i) x (Pi.single j 1) = if i = j then (1 : ℝ) else 0 := by
    intro x
    rw [(hasFDerivAt_apply i x).fderiv]
    simp [Pi.single_apply]
  have h1 : Integrable (fun x : Fin K → ℝ =>
      fderiv ℝ (fun x : Fin K → ℝ => x i) x (Pi.single j 1) * p x) := by
    simp_rw [hfd]
    exact (int_p hp).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Fin K → ℝ))) (f := fun x : Fin K → ℝ => x i) (g := p)
    (v := Pi.single j 1) h1 (int_xg hp hQ i j) (int_xp hp i) (fun x _ => by fun_prop)
    (fun x _ => hp.contDiff.differentiable (by norm_num) x)
  simp_rw [hfd] at h
  rw [integral_const_mul, hp.integral_eq_one, mul_one] at h
  exact h

theorem mulVec_apply' (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) (i : Fin K) :
    (A *ᵥ x) i = ∑ j, A i j * x j := by
  simp [Matrix.mulVec, dotProduct]

theorem Axxp_eq (A : Matrix (Fin K) (Fin K) ℝ) (i k : Fin K) (x : Fin K → ℝ) :
    (A *ᵥ x) i * x k * p x = ∑ j, A i j * (x j * x k * p x) := by
  rw [mulVec_apply', Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem int_Axxp (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (i k : Fin K) :
    Integrable fun x : Fin K → ℝ => (A *ᵥ x) i * x k * p x := by
  simp_rw [Axxp_eq]
  exact integrable_finsetSum _ fun j _ => (int_xxp hp j k).const_mul _

theorem int_Ax_x (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) (i k : Fin K) :
    ∫ x : Fin K → ℝ, (A *ᵥ x) i * x k * p x = if i = k then (1 : ℝ) else 0 := by
  simp_rw [Axxp_eq]
  rw [integral_finsetSum _ fun j _ => (int_xxp hp j k).const_mul _]
  simp_rw [integral_const_mul]
  have := congrFun (congrFun hAS i) k
  simpa [Matrix.mul_apply, covMat, Matrix.one_apply] using this

theorem AxAxp_eq (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (x : Fin K → ℝ) :
    (A *ᵥ x) i * (A *ᵥ x) i * p x = ∑ k, A i k * ((A *ᵥ x) i * x k * p x) := by
  have h : ∑ k, A i k * ((A *ᵥ x) i * x k * p x) = (∑ k, A i k * x k) * ((A *ᵥ x) i * p x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h, ← mulVec_apply']
  ring

theorem int_AxAxp (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => (A *ᵥ x) i * (A *ᵥ x) i * p x := by
  simp_rw [AxAxp_eq]
  exact integrable_finsetSum _ fun k _ => (int_Axxp hp A i k).const_mul _

theorem int_Ax_Ax (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) (i : Fin K) :
    ∫ x : Fin K → ℝ, (A *ᵥ x) i * (A *ᵥ x) i * p x = A i i := by
  simp_rw [AxAxp_eq]
  rw [integral_finsetSum _ fun k _ => (int_Axxp hp A i k).const_mul _]
  simp_rw [integral_const_mul, int_Ax_x hp A hAS]
  simp

theorem gAx_eq (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (x : Fin K → ℝ) :
    partialDeriv p i x * (A *ᵥ x) i = ∑ j, A i j * (x j * partialDeriv p i x) := by
  rw [mulVec_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem int_gAx (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => partialDeriv p i x * (A *ᵥ x) i := by
  simp_rw [gAx_eq]
  exact integrable_finsetSum _ fun j _ => (int_xg hp hQ j i).const_mul _

theorem int_g_Ax (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    ∫ x : Fin K → ℝ, partialDeriv p i x * (A *ᵥ x) i = -A i i := by
  simp_rw [gAx_eq]
  rw [integral_finsetSum _ fun j _ => (int_xg hp hQ j i).const_mul _]
  simp_rw [integral_const_mul, ibp hp hQ]
  simp

/-- The integrand `|∇p / p + A x|² p`, expanded. -/
noncomputable def Rf (p : (Fin K → ℝ) → ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) : ℝ :=
  Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x

theorem Rf_mul (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    Rf p A x * p x = ∑ i, (partialDeriv p i x + (A *ᵥ x) i * p x) ^ 2 := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [grad_zero hp h0.symm i]
    simp
  · have hQ : Qf p x * p x = ∑ k, partialDeriv p k x ^ 2 := by
      simp only [Qf, hpos, if_true]
      field_simp
    unfold Rf
    rw [add_mul, add_mul, hQ]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Rf_nonneg (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    0 ≤ Rf p A x := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · unfold Rf
    have hg : ∀ i, partialDeriv p i x = 0 := fun i => grad_zero hp h0.symm i
    simp [hg, ← h0, Qf]
  · have h := Rf_mul hp A x
    have h2 : 0 ≤ Rf p A x * p x := by
      rw [h]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_left h2 hpos

theorem int_Rf (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) : Integrable (Rf p A) := by
  have : Rf p A = fun x => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i
      + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := rfl
  rw [this]
  exact (hQ.add ((integrable_finsetSum _ fun i _ => int_gAx hp hQ A i).const_mul 2)).add
    (integrable_finsetSum _ fun i _ => int_AxAxp hp A i)

theorem integral_Rf (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (hAS : A * covMat p = 1) :
    ∫ x, Rf p A x = (∫ x, Qf p x) - A.trace := by
  have : Rf p A = fun x => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i
      + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := rfl
  rw [this]
  have hB : Integrable (fun x : Fin K → ℝ => 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i) :=
    (integrable_finsetSum _ fun i _ => int_gAx hp hQ A i).const_mul 2
  have hC : Integrable (fun x : Fin K → ℝ => ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x) :=
    integrable_finsetSum _ fun i _ => int_AxAxp hp A i
  have hAB : Integrable (fun x : Fin K → ℝ => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i) :=
    hQ.add hB
  beta_reduce
  rw [integral_add hAB hC, integral_add hQ hB,
    integral_const_mul, integral_finsetSum _ fun i _ => int_gAx hp hQ A i,
    integral_finsetSum _ fun i _ => int_AxAxp hp A i]
  simp_rw [int_g_Ax hp hQ A, int_Ax_Ax hp A hAS]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_neg_distrib]
  ring

/-- Trace of `A` as a second moment: in particular it is nonnegative. -/
theorem trace_eq_integral (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) :
    A.trace = ∫ x, ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := by
  rw [integral_finsetSum _ fun i _ => int_AxAxp hp A i]
  simp_rw [int_Ax_Ax hp A hAS]
  rfl

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

open scoped MatrixOrder in
theorem exists_sqrt (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∃ C : Matrix (Fin K) (Fin K) ℝ, C * C = S ∧ Cᵀ = C := by
  refine ⟨CFC.sqrt S, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, ?_⟩
  have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem gauss_integral (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) =
      Real.sqrt S.det * (Real.sqrt (2 * Real.pi)) ^ K := by
  obtain ⟨C, hCC, hCt⟩ := exists_sqrt S hS
  have hdetS := hS.det_pos
  have hdet2 : C.det * C.det = S.det := by rw [← Matrix.det_mul, hCC]
  have hdetC : C.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet2
    exact hdetS.ne hdet2
  set B := C⁻¹ with hB
  have hBt : Bᵀ = B := by rw [hB, Matrix.transpose_nonsing_inv, hCt]
  have hSinv : S⁻¹ = B * B := by rw [← hCC, Matrix.mul_inv_rev]
  have hquad : ∀ x : Fin K → ℝ, x ⬝ᵥ (S⁻¹ *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    intro x
    rw [hSinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt]
  let F : (Fin K → ℝ) → ℝ := fun y => Real.exp (-(1 / 2) * (y ⬝ᵥ y))
  have hFcont : Continuous F := by simp only [F, dotProduct]; fun_prop
  have hdetB : B.det ≠ 0 := by
    rw [hB, Matrix.det_nonsing_inv]
    simpa using hdetC
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdetB
  have h1 : ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) =
      ∫ x, F (Matrix.toLin' B x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [F, Matrix.toLin'_apply, hquad]
  have h2 : ∫ x, F (Matrix.toLin' B x) = ∫ y, F y ∂(Measure.map (Matrix.toLin' B) volume) :=
    (integral_map (Matrix.toLin' B).continuous_of_finiteDimensional.measurable.aemeasurable
      hFcont.aestronglyMeasurable).symm
  have h3 : ∫ y, F y = (Real.sqrt (2 * Real.pi)) ^ K := by
    have hF : ∀ y : Fin K → ℝ, F y = ∏ i, Real.exp (-(1 / 2) * (y i) ^ 2) := by
      intro y
      simp only [F, dotProduct]
      rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [sq]
    simp_rw [hF]
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin K => fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    ring
  rw [h1, h2, hmap, integral_smul_measure, h3, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  congr 1
  rw [hB, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, ← hdet2, Real.sqrt_mul_self_eq_abs]

theorem gauss_norm (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∫ x, gaussDensity S x = 1 := by
  have hdetS := hS.det_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have : gaussDensity S = fun x => (2 * Real.pi) ^ (-(K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) := rfl
  rw [this, integral_const_mul, gauss_integral S hS, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul h2π.le]
  have e1 : (2 * Real.pi) ^ (-(K : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ)) = 1 := by
    rw [← Real.rpow_add h2π]
    have : -(K : ℝ) / 2 + 1 / 2 * (K : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have e2 : S.det ^ (-(1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdetS]
    norm_num
  calc (2 * Real.pi) ^ (-(K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ)))
      = ((2 * Real.pi) ^ (-(K : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ))) *
        (S.det ^ (-(1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) := by ring
    _ = 1 := by rw [e1, e2, mul_one]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

theorem gform_diff (A : Matrix (Fin K) (Fin K) ℝ) (c : ℝ) :
    Differentiable ℝ fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by
  have : (fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) =
      fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * ∑ i, x i * ∑ j, A i j * x j) := by
    funext x
    simp [dotProduct, Matrix.mulVec]
  rw [this]
  fun_prop

/-- Partial derivatives of `c · exp(-½ xᵀ A x)` for symmetric `A`. -/
theorem gform_partial (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = A) (c : ℝ) (i : Fin K)
    (x : Fin K → ℝ) :
    partialDeriv (fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) i x =
      -((A *ᵥ x) i) * (c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) := by
  set v : Fin K → ℝ := Pi.single i 1 with hv
  have hv1 : v ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := by simp [hv]
  have hv2 : x ⬝ᵥ (A *ᵥ v) = (A *ᵥ x) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
    simp [hv]
  have hexp : ∀ t : ℝ, (x + t • v) ⬝ᵥ (A *ᵥ (x + t • v)) =
      x ⬝ᵥ (A *ᵥ x) + t * (2 * (A *ᵥ x) i) + t ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
    intro t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hv1, hv2]
    ring
  unfold partialDeriv
  rw [← (gform_diff A c x).lineDeriv_eq_fderiv]
  have hline : HasDerivAt (fun t : ℝ => c * Real.exp (-(1 / 2) * ((x + t • v) ⬝ᵥ (A *ᵥ (x + t • v)))))
      (-((A *ᵥ x) i) * (c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))))) 0 := by
    simp_rw [hexp]
    have h0 := ((hasDerivAt_const (0 : ℝ) (x ⬝ᵥ (A *ᵥ x))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (A *ᵥ x) i))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ⬝ᵥ (A *ᵥ v)))
    have h1 := ((h0.const_mul (-(1 / 2 : ℝ))).exp).const_mul c
    refine h1.congr_deriv ?_
    simp
    ring
  exact hline.deriv

theorem fderiv_eq_sum {f : (Fin K → ℝ) → ℝ} (x v : Fin K → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin K → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [map_smul]

/-- If `∇p = -(A x) p` everywhere, then `p` is a multiple of `exp(-½ xᵀ A x)`. -/
theorem const_of_ode (p : (Fin K → ℝ) → ℝ) (hp : Differentiable ℝ p)
    (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = A)
    (hT : ∀ x i, partialDeriv p i x + (A *ᵥ x) i * p x = 0) (x : Fin K → ℝ) :
    p x = p 0 * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by
  let E : (Fin K → ℝ) → ℝ := fun x => 1 * Real.exp (-(1 / 2) * (x ⬝ᵥ ((-A) *ᵥ x)))
  have hEd : Differentiable ℝ E := gform_diff (-A) 1
  have hEp : ∀ x i, partialDeriv E i x = (A *ᵥ x) i * E x := by
    intro x i
    have h := gform_partial (-A) (by rw [Matrix.transpose_neg, hA]) 1 i x
    rw [h]
    simp [E, Matrix.neg_mulVec]
  have hqd : Differentiable ℝ fun x => p x * E x := hp.mul hEd
  have hzero : ∀ y, fderiv ℝ (fun x => p x * E x) y = 0 := by
    intro y
    ext w
    rw [fderiv_eq_sum]
    simp only [ContinuousLinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [fderiv_fun_mul (hp y) (hEd y)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ E y (Pi.single i 1) = (A *ᵥ y) i * E y := hEp y i
    have h2 : fderiv ℝ p y (Pi.single i 1) = -((A *ᵥ y) i * p y) := by
      have := hT y i
      unfold partialDeriv at this
      linarith
    rw [h1, h2]
    ring
  have hconst := is_const_of_fderiv_eq_zero hqd hzero x 0
  have hE0 : E 0 = 1 := by simp [E]
  have hEx : E x * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) = 1 := by
    simp only [E, one_mul, Matrix.neg_mulVec, dotProduct_neg]
    rw [← Real.exp_add]
    simp
  rw [hE0, mul_one] at hconst
  calc p x = p x * (E x * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) := by rw [hEx, mul_one]
    _ = (p x * E x) * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by ring
    _ = p 0 * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by rw [hconst]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ} {p : (Fin K → ℝ) → ℝ}

theorem covMat_transpose (p : (Fin K → ℝ) → ℝ) : (covMat p)ᵀ = covMat p := by
  ext i j
  change ∫ x, x j * x i * p x = ∫ x, x i * x j * p x
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem inv_facts (hcov : (covMat p).PosDef) :
    (covMat p)⁻¹ * covMat p = 1 ∧ ((covMat p)⁻¹)ᵀ = (covMat p)⁻¹ := by
  refine ⟨Matrix.nonsing_inv_mul _ hcov.det_pos.ne'.isUnit, ?_⟩
  rw [Matrix.transpose_nonsing_inv, covMat_transpose]

theorem fisher_of_form (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef) (c : ℝ) (hc : 0 < c)
    (hform : ∀ x, p x = c * Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x)))) :
    fisherInfo p = ENNReal.ofReal ((covMat p)⁻¹.trace) := by
  obtain ⟨hAS, hAt⟩ := inv_facts hcov
  have hpos : ∀ x, 0 < p x := fun x => by rw [hform]; positivity
  have hg : ∀ x i, partialDeriv p i x = -(((covMat p)⁻¹ *ᵥ x) i) * p x := by
    intro x i
    have h1 : partialDeriv p i x = partialDeriv (fun x : Fin K → ℝ =>
        c * Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x)))) i x :=
      congrArg (fun f => partialDeriv f i x) (funext hform)
    rw [h1, gform_partial _ hAt c i x, ← hform]
  have hQ : ∀ x, Qf p x = ∑ i, ((covMat p)⁻¹ *ᵥ x) i * ((covMat p)⁻¹ *ᵥ x) i * p x := by
    intro x
    simp only [Qf, hpos x, if_true, hg]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos x).ne'
    field_simp
  rw [fisherInfo_eq, trace_eq_integral hp _ hAS]
  simp_rw [hQ]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => int_AxAxp hp _ i)
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_self_nonneg _) (hpos x).le)]

theorem main (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef) :
    ENNReal.ofReal ((covMat p)⁻¹.trace) ≤ fisherInfo p ∧
    (fisherInfo p = ENNReal.ofReal ((covMat p)⁻¹.trace) ↔ p = gaussDensity (covMat p)) := by
  obtain ⟨hAS, hAt⟩ := inv_facts hcov
  have hQnn : ∀ x, 0 ≤ Qf p x := Qf_nonneg hp
  have hfin : fisherInfo p ≠ ∞ →
      Integrable (Qf p) ∧ fisherInfo p = ENNReal.ofReal (∫ x, Qf p x) := by
    intro h
    have hi : Integrable (Qf p) := ⟨(meas_Qf hp).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hQnn), ← fisherInfo_eq]
      exact lt_top_iff_ne_top.mpr h⟩
    exact ⟨hi, by
      rw [fisherInfo_eq, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hQnn)]⟩
  have htr : 0 ≤ ((covMat p)⁻¹).trace := by
    rw [trace_eq_integral hp _ hAS]
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_self_nonneg _) (hp.nonneg x)
  have hle : fisherInfo p ≠ ∞ → ((covMat p)⁻¹).trace ≤ ∫ x, Qf p x := by
    intro h
    obtain ⟨hi, -⟩ := hfin h
    have h1 := integral_Rf hp hi _ hAS
    have h2 : 0 ≤ ∫ x, Rf p (covMat p)⁻¹ x := integral_nonneg (Rf_nonneg hp _)
    linarith
  have hcG : 0 < (2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcov.det_pos _)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : fisherInfo p = ∞
    · rw [h]; exact le_top
    · rw [(hfin h).2]; exact ENNReal.ofReal_le_ofReal (hle h)
  · intro heq
    have h : fisherInfo p ≠ ∞ := by rw [heq]; exact ENNReal.ofReal_ne_top
    obtain ⟨hi, hJ⟩ := hfin h
    have hval : ∫ x, Qf p x = ((covMat p)⁻¹).trace := by
      rw [hJ] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hQnn) htr).mp heq
    have hR0 : ∫ x, Rf p (covMat p)⁻¹ x = 0 := by rw [integral_Rf hp hi _ hAS, hval, sub_self]
    have hae : Rf p (covMat p)⁻¹ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (Rf_nonneg hp _) (int_Rf hp hi _)).mp hR0
    have hAc : ∀ i, Continuous fun x : Fin K → ℝ => ((covMat p)⁻¹ *ᵥ x) i := fun i =>
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    let T : (Fin K → ℝ) → ℝ := fun x =>
      ∑ i, (partialDeriv p i x + ((covMat p)⁻¹ *ᵥ x) i * p x) ^ 2
    have hTc : Continuous T :=
      continuous_finset_sum _ fun i _ =>
        ((cont_partial hp i).add ((hAc i).mul hp.contDiff.continuous)).pow 2
    have hT0 : T = fun _ => 0 := by
      refine (Continuous.ae_eq_iff_eq (μ := (volume : Measure (Fin K → ℝ))) hTc continuous_const).mp ?_
      filter_upwards [hae] with x hx
      simp only [T]
      rw [← Rf_mul hp, hx]
      simp
    have hT : ∀ x i, partialDeriv p i x + ((covMat p)⁻¹ *ᵥ x) i * p x = 0 := by
      intro x i
      have h0 := congrFun hT0 x
      simp only [T] at h0
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0 i
        (Finset.mem_univ i)
      exact (pow_eq_zero_iff two_ne_zero).mp h'
    have hform := const_of_ode p (hp.contDiff.differentiable (by norm_num)) _ hAt hT
    have e1 : p 0 * ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) = 1 := by
      rw [← integral_const_mul]
      exact (integral_congr_ae (Eventually.of_forall fun x => (hform x).symm)).trans
        hp.integral_eq_one
    have e2 : ((2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2)) *
        ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) = 1 := by
      rw [← integral_const_mul]
      exact gauss_norm (covMat p) hcov
    have hZne : ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e2
      exact zero_ne_one e2
    have hc : p 0 = (2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2) :=
      mul_right_cancel₀ hZne (e1.trans e2.symm)
    funext x
    rw [hform x, hc]
    rfl
  · intro h
    exact fisher_of_form hp hcov _ hcG (fun x => congrFun h x)

end LeJEPAAux

theorem solution {K : ℕ} (p : (Fin K → ℝ) → ℝ) (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef) :
    ENNReal.ofReal ((covMat p)⁻¹.trace) ≤ fisherInfo p ∧
    (fisherInfo p = ENNReal.ofReal ((covMat p)⁻¹.trace) ↔ p = gaussDensity (covMat p)) :=
  LeJEPAAux.main hp hcov
