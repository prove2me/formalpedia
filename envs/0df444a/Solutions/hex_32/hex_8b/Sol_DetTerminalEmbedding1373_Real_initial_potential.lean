-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.initial_potential
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:35:09.754275+00:00
-- url     : https://prove2.me/submissions/3184d7de-e982-484a-bb5b-5610943a8410

import Definitions.hex_b6.hex_54.Def_DetTerminalEmbedding1373_Real_potential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace DetTerminalEmbedding1373.Real

private noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

private lemma lintegral_exp_quad_gamma1 (a : ℝ) (ha : a < 1 / 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x ^ 2)) ∂gamma1 =
      ENNReal.ofReal (1 / Real.sqrt (1 - 2 * a)) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have h1m2a : 0 < 1 - 2 * a := by linarith
  have hEq : gamma1 = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    have h := gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)
    simpa [gamma1, gaussianPDF_def] using h
  rw [hEq, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal
    (by fun_prop)]
  have hprod : ∀ x : ℝ, ((fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) *
      (fun x => ENNReal.ofReal (Real.exp (a * x ^ 2)))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one, mul_assoc]
    rw [← Real.exp_add]
    congr 2; ring
  simp_rw [hprod]
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
  rw [integral_const_mul, integral_gaussian (1 / 2 - a)]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt h2pi)),
    one_div (Real.sqrt _), ← Real.sqrt_inv]
  congr 1
  field_simp [ne_of_gt hpi, ne_of_gt hb, ne_of_gt h1m2a]

private lemma integral_cexp_gamma1 (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂gamma1 =
      Complex.exp (-(((t : ℂ) ^ 2) / 2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  have hL : (fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) =
      fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; congr 1; push_cast; ring
  rw [hL]
  change ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 = _
  rw [h]; simp

private lemma integral_cexp_pi {d : ℕ} (c : Fin d → ℝ) :
    ∫ z : Fin d → ℝ, Complex.exp (Complex.I * ((∑ i, c i * z i : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin d => gamma1) =
      Complex.exp (-((((∑ i, (c i) ^ 2 : ℝ) : ℂ)) / 2)) := by
  have hprod : (fun z : Fin d → ℝ => Complex.exp (Complex.I * ((∑ i, c i * z i : ℝ) : ℂ))) =
      fun z => ∏ i, Complex.exp (Complex.I * ((c i * z i : ℝ) : ℂ)) := by
    ext z; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  rw [hprod, integral_fin_nat_prod_eq_prod
    (f := fun i z => Complex.exp (Complex.I * ((c i * z : ℝ) : ℂ)))]
  simp_rw [integral_cexp_gamma1, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma gauss_ortho_invariant {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) :
    (Measure.pi fun _ : Fin d => gamma1).map (fun x => (U (WithLp.toLp 2 x)).ofLp) =
      Measure.pi fun _ : Fin d => gamma1 := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gamma1
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let e : (Fin d → ℝ) ≃ᵐ E d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.toMeasurableEquiv
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x => (U (WithLp.toLp 2 x)).ofLp
  have hf_meas : Measurable f := (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.comp
    (U.continuous.measurable.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable)
  suffices hmap : (μ.map f).map e = μ.map e by
    have := congrArg (Measure.map e.symm) hmap
    simpa [Measure.map_map e.symm.measurable e.measurable] using this
  have : IsFiniteMeasure ((μ.map f).map e) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun ?_
  ext ξ
  rw [charFun_apply, charFun_apply,
    integral_map e.measurable.aemeasurable (by fun_prop),
    integral_map e.measurable.aemeasurable (by fun_prop),
    integral_map hf_meas.aemeasurable (by fun_prop)]
  have hR_inner : ∀ x : Fin d → ℝ, ⟪e x, ξ⟫_ℝ = ∑ i, ξ i * x i := by
    intro x; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, e]
    refine Finset.sum_congr rfl fun i _ => rfl
  have hL_inner : ∀ x : Fin d → ℝ, ⟪e (f x), ξ⟫_ℝ = ∑ i, (U.symm ξ) i * x i := by
    intro x
    have hef : e (f x) = U (e x) := rfl
    rw [hef]
    have h1 : ⟪U (e x), ξ⟫_ℝ = ⟪e x, U.symm ξ⟫_ℝ := by
      have := U.inner_map_map (e x) (U.symm ξ)
      simpa using this
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, e]
    refine Finset.sum_congr rfl fun i _ => rfl
  simp_rw [hL_inner, hR_inner]
  have hmulI : ∀ (c : Fin d → ℝ),
      (fun x : Fin d → ℝ => Complex.exp (((∑ i, c i * x i : ℝ) : ℂ) * Complex.I)) =
      fun x => Complex.exp (Complex.I * ((∑ i, c i * x i : ℝ) : ℂ)) := by
    intro c; ext x; congr 1; ring
  rw [hmulI, hmulI, integral_cexp_pi, integral_cexp_pi]
  congr 3
  have hnorm : ‖U.symm ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [U.symm.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
  have hnorm' : ∑ i : Fin d, ((U.symm ξ) i) ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  exact_mod_cast hnorm'

private lemma neg_half_log_one_sub_le (u : ℝ) (hu : |u| < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - u) ≤ u / 2 + u ^ 2 / (4 * (1 - |u|)) := by
  have h1mu : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have h1mabs : 0 < 1 - |u| := by linarith
  suffices h : 0 ≤ Real.log (1 - u) + u + u ^ 2 / (2 * (1 - |u|)) by
    have hdiv : u ^ 2 / (4 * (1 - |u|)) = (1 / 2) * (u ^ 2 / (2 * (1 - |u|))) := by
      field_simp [ne_of_gt h1mabs]; ring
    linarith
  by_cases hu0 : 0 ≤ u
  · rw [abs_of_nonneg hu0]
    let g : ℝ → ℝ := fun x => Real.log (1 - x) + x + x ^ 2 / (2 * (1 - x))
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · intro x hx
        have hx1 : 1 - x ≠ 0 := by linarith [hx.2, (abs_lt.mp hu).2]
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
          Real.continuousAt_log hx1 |>.comp (continuous_const.sub continuous_id).continuousAt
        have h2 : ContinuousAt (fun t : ℝ => t ^ 2 / (2 * (1 - t))) x :=
          (continuous_pow 2).continuousAt.div
            (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt
            (mul_ne_zero two_ne_zero hx1)
        exact (h1.add continuous_id.continuousAt).add h2
      · intro x hx
        have hx' := interior_subset hx
        have hx1 : 1 - x ≠ 0 := by linarith [hx'.2, (abs_lt.mp hu).2]
        have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx1
          simpa [neg_div, one_div] using this
        have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t)))
            ((2 * x * (2 * (1 - x)) - x ^ 2 * (-2)) / (2 * (1 - x)) ^ 2) x := by
          have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
            simpa using this
          exact hnum.div hden (mul_ne_zero two_ne_zero hx1)
        exact ((hd1.add (hasDerivAt_id x)).add hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hx1 : 0 < 1 - x := by linarith [hx'.2, (abs_lt.mp hu).2]
        have hx1_ne : 1 - x ≠ 0 := ne_of_gt hx1
        have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx1_ne
          simpa [neg_div, one_div] using this
        have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t)))
            ((2 * x * (2 * (1 - x)) - x ^ 2 * (-2)) / (2 * (1 - x)) ^ 2) x := by
          have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
            simpa using this
          exact hnum.div hden (mul_ne_zero two_ne_zero hx1_ne)
        have hdg : HasDerivAt g
            (-(1 - x)⁻¹ + 1 + (2 * x * (2 * (1 - x)) - x ^ 2 * (-2)) / (2 * (1 - x)) ^ 2) x :=
          (hd1.add (hasDerivAt_id x)).add hd2
        rw [hdg.deriv]
        have hcalc : -(1 - x)⁻¹ + 1 + (2 * x * (2 * (1 - x)) - x ^ 2 * (-2)) / (2 * (1 - x)) ^ 2 =
            x ^ 2 / (2 * (1 - x) ^ 2) := by
          field_simp [hx1_ne]; ring
        rw [hcalc]; positivity
    have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rwa [hg0] at this
  · push Not at hu0
    have hle : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - |u|)) := by
      have h1 : 2 * (1 - |u|) ≤ 2 := by linarith [abs_nonneg u]
      have hpos : 0 < 2 * (1 - |u|) := by linarith
      exact div_le_div_of_nonneg_left (sq_nonneg u) hpos h1
    suffices h0 : 0 ≤ Real.log (1 - u) + u + u ^ 2 / 2 by linarith
    let h : ℝ → ℝ := fun x => Real.log (1 - x) + x + x ^ 2 / 2
    have hh0 : h 0 = 0 := by simp [h]
    have hanti : AntitoneOn h (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · intro x hx
        have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
          Real.continuousAt_log hx1 |>.comp (continuous_const.sub continuous_id).continuousAt
        exact (h1.add continuous_id.continuousAt).add ((continuous_pow 2).div_const 2).continuousAt
      · intro x hx
        have hx' := interior_subset hx
        have hx1 : 1 - x ≠ 0 := by linarith [hx'.2]
        have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx1
          simpa [neg_div, one_div] using this
        have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          simpa using this
        exact ((hd1.add (hasDerivAt_id x)).add hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hx1 : 0 < 1 - x := by linarith [hx'.2]
        have hx1_ne : 1 - x ≠ 0 := ne_of_gt hx1
        have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx1_ne
          simpa [neg_div, one_div] using this
        have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          simpa using this
        have hdh : HasDerivAt h (-(1 - x)⁻¹ + 1 + x) x :=
          (hd1.add (hasDerivAt_id x)).add hd2
        rw [hdh.deriv]
        have hcalc : -(1 - x)⁻¹ + 1 + x = -(x ^ 2 / (1 - x)) := by
          field_simp [hx1_ne]; ring
        rw [hcalc]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) (le_of_lt hx1))
    have := hanti ⟨le_rfl, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_rfl⟩ (le_of_lt hu0)
    rwa [hh0] at this

private lemma lintegral_pi_prod_eq_prod {d : ℕ} (f : Fin d → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, f i (x i) ∂(Measure.pi fun _ : Fin d => gamma1) =
      ∏ i : Fin d, ∫⁻ t : ℝ, f i t ∂gamma1 := by
  induction d with
  | zero =>
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => gamma1) := inferInstance
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gamma1) 0
    have hrew : ∀ x : Fin (d + 1) → ℝ, ∏ i : Fin (d + 1), f i (x i) =
        (fun p : ℝ × (Fin d → ℝ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) (e x) := by
      intro x
      rw [Fin.prod_univ_succ]
      rfl
    have hmp := mp.lintegral_comp_emb e.measurableEmbedding
      (fun p : ℝ × (Fin d → ℝ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
    dsimp only [e] at hrew hmp
    simp_rw [hrew]
    rw [hmp]
    have hg_meas : Measurable (fun y : Fin d → ℝ => ∏ j : Fin d, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin d → ℝ => ∏ j : Fin d, f j.succ (y j))
      (hf 0).aemeasurable hg_meas.aemeasurable,
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma row_mgf_le {d : ℕ} (v : E d) (hv : ‖v‖ = 1) (t δ : ℝ)
    (hδ : 0 < δ) (_hδ1 : δ ≤ 1) (ht : |t| = δ / (2 * (1 + δ))) :
    ∫⁻ g : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (t * ((∑ j : Fin d, v j * g j) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (g j) ^ 2)))
        ∂(Measure.pi fun _ : Fin d => gamma1) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * (1 + δ))) := by
  let B : Matrix (Fin d) (Fin d) ℝ := fun a b => if a = b then 0 else v a * v b
  have hB : B.IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply]
    simp only [star_trivial, B]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h', mul_comm]
  let b := hB.eigenvectorBasis
  let ev := hB.eigenvalues
  have hB_symm : (Matrix.toEuclideanLin B).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have heig_apply : ∀ k : Fin d, Matrix.toEuclideanLin B (b k) = ev k • b k := by
    intro k
    have hmul := hB.mulVec_eigenvectorBasis k
    ext j
    have hM : Matrix.toEuclideanLin B (b k) = Matrix.toLpLin 2 2 B (b k) := rfl
    rw [hM, Matrix.toLpLin_apply]
    simpa [ev, b, PiLp.smul_apply] using congrFun hmul j
  have hquad_eq : ∀ g : Fin d → ℝ,
      (∑ j : Fin d, v j * g j) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (g j) ^ 2 =
        inner ℝ (WithLp.toLp 2 g) (Matrix.toEuclideanLin B (WithLp.toLp 2 g)) := by
    intro g
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hM : Matrix.toEuclideanLin B (WithLp.toLp 2 g) = Matrix.toLpLin 2 2 B (WithLp.toLp 2 g) := rfl
    rw [hM, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Fin d, v j * g j) ^ 2 = ∑ a : Fin d, ∑ c : Fin d, (v a * v c) * (g a * g c) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    have hdiag : ∑ c : Fin d, (if a = c then (0 : ℝ) else v a * v c) * g c * g a =
        (∑ c : Fin d, v a * v c * (g a * g c)) - v a ^ 2 * g a ^ 2 := by
      have hsplit : ∑ c : Fin d, v a * v c * (g a * g c) =
          v a ^ 2 * g a ^ 2 + ∑ c ∈ Finset.univ.erase a, v a * v c * (g a * g c) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1; ring
      have hsplit2 : ∑ c : Fin d, (if a = c then (0 : ℝ) else v a * v c) * g c * g a =
          ∑ c ∈ Finset.univ.erase a, v a * v c * (g a * g c) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : a ≠ c := (Finset.mem_erase.mp hc).1.symm
        simp only [if_neg hne]; ring
      linarith
    exact hdiag.symm
  have heig_diag : ∀ x : E d,
      inner ℝ x (Matrix.toEuclideanLin B x) = ∑ k : Fin d, ev k * (b.repr x k) ^ 2 := by
    intro x
    have hx : x = ∑ k : Fin d, (b.repr x k) • b k := (b.sum_repr x).symm
    have hBx : Matrix.toEuclideanLin B x = ∑ k : Fin d, (ev k * b.repr x k) • b k := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, heig_apply k, smul_smul, mul_comm]
    rw [hBx, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_comm (b k) x]
    have hrep : inner ℝ (b k) x = b.repr x k := (b.repr_apply_apply x k).symm
    rw [hrep]; ring
  -- Spectral properties of B: trace = 0, Frobenius sq ≤ 1, |ev k| ≤ 1
  have htr0 : ∑ k : Fin d, ev k = 0 := by
    have htr := hB.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    have hBtr : Matrix.trace B = 0 := by
      unfold Matrix.trace Matrix.diag B; simp
    linarith
  have hv_sq : ∑ j : Fin d, (v j) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hev_abs : ∀ k : Fin d, |ev k| ≤ 1 := by
    intro k
    have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hevk : ev k = inner ℝ (b k) (Matrix.toEuclideanLin B (b k)) := by
      rw [heig_apply k, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hbk_norm, one_pow, mul_one]
    have hq := hquad_eq (b k).ofLp
    have hbk_eq : WithLp.toLp 2 (b k).ofLp = b k := rfl
    rw [hbk_eq] at hq
    rw [hevk, ← hq]
    have h1_nn : 0 ≤ (∑ j : Fin d, v j * (b k) j) ^ 2 := sq_nonneg _
    have h1_le : (∑ j : Fin d, v j * (b k) j) ^ 2 ≤ 1 := by
      have hinner : ∑ j : Fin d, v j * (b k) j = inner ℝ (b k) v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
      rw [hinner]
      have hcs := abs_real_inner_le_norm (b k) v
      rw [hbk_norm, hv, mul_one] at hcs
      have ⟨ha, hb⟩ := abs_le.mp hcs
      nlinarith
    have h2_nn : 0 ≤ ∑ j : Fin d, (v j) ^ 2 * ((b k) j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2_le : ∑ j : Fin d, (v j) ^ 2 * ((b k) j) ^ 2 ≤ 1 := by
      calc ∑ j : Fin d, (v j) ^ 2 * ((b k) j) ^ 2
          ≤ ∑ j : Fin d, (v j) ^ 2 * 1 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hcoord : |(b k) j| ≤ ‖b k‖ := by
              have := PiLp.norm_apply_le (b k) j
              simpa [Real.norm_eq_abs] using this
            rw [hbk_norm] at hcoord
            have ⟨ha, hb⟩ := abs_le.mp hcoord
            nlinarith
        _ = 1 := by simp [hv_sq]
    rw [abs_le]; constructor <;> linarith
  have hev_sq : ∑ k : Fin d, (ev k) ^ 2 ≤ 1 := by
    have h1 : ∑ k : Fin d, (ev k) ^ 2 = ∑ k : Fin d, ‖Matrix.toEuclideanLin B (b k)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heig_apply k, norm_smul, b.orthonormal.1 k, mul_one,
        Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : Fin d, ‖Matrix.toEuclideanLin B (b k)‖ ^ 2 =
        ∑ r : Fin d, ∑ k : Fin d, (inner ℝ (EuclideanSpace.single r (1 : ℝ)) (Matrix.toEuclideanLin B (b k))) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, Real.norm_eq_abs, sq_abs]
    have h3 : ∀ r : Fin d, ∑ k : Fin d, (inner ℝ (EuclideanSpace.single r (1 : ℝ)) (Matrix.toEuclideanLin B (b k))) ^ 2 =
        ‖Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ))‖ ^ 2 := by
      intro r
      have hsymm : ∀ k : Fin d,
          inner ℝ (EuclideanSpace.single r (1 : ℝ)) (Matrix.toEuclideanLin B (b k)) =
            inner ℝ (b k) (Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ))) := by
        intro k
        have := hB_symm (EuclideanSpace.single r (1 : ℝ)) (b k)
        simpa [real_inner_comm] using this.symm
      simp_rw [hsymm]
      have hparseval := b.sum_sq_inner_left (Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ)))
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hparseval
    have h4 : ∑ r : Fin d, ‖Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ))‖ ^ 2 ≤ 1 := by
      calc ∑ r : Fin d, ‖Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ))‖ ^ 2
          = ∑ r : Fin d, ∑ j : Fin d, (B j r) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hM : Matrix.toEuclideanLin B (EuclideanSpace.single r (1 : ℝ)) =
                Matrix.toLpLin 2 2 B (EuclideanSpace.single r (1 : ℝ)) := rfl
            rw [hM, Matrix.toLpLin_apply]
            simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ r : Fin d, ∑ j : Fin d, (v j) ^ 2 * (v r) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
            dsimp only [B]
            split_ifs
            · rw [zero_pow two_ne_zero]; positivity
            · rw [mul_pow]
        _ = (∑ j : Fin d, (v j) ^ 2) * (∑ r : Fin d, (v r) ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by rw [hv_sq, mul_one]
    rw [h1, h2]
    simp_rw [h3]
    exact h4
  -- Change of variables via orthogonal invariance of b.repr
  let μ := Measure.pi fun _ : Fin d => gamma1
  have hinv : μ.map (fun x => (b.repr (WithLp.toLp 2 x)).ofLp) = μ :=
    gauss_ortho_invariant b.repr
  have hrew : (fun g : Fin d → ℝ =>
      ENNReal.ofReal (Real.exp (t * ((∑ j : Fin d, v j * g j) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (g j) ^ 2)))) =
      fun g => ∏ k : Fin d, ENNReal.ofReal (Real.exp ((t * ev k) * ((b.repr (WithLp.toLp 2 g)).ofLp k) ^ 2)) := by
    ext g
    rw [hquad_eq, heig_diag, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun k _ => le_of_lt (Real.exp_pos _))]
    refine Finset.prod_congr rfl fun k _ => by congr 2; ring
  have hpush : ∫⁻ g : Fin d → ℝ,
        ∏ k : Fin d, ENNReal.ofReal (Real.exp ((t * ev k) * ((b.repr (WithLp.toLp 2 g)).ofLp k) ^ 2)) ∂μ =
      ∫⁻ y : Fin d → ℝ, ∏ k : Fin d, ENNReal.ofReal (Real.exp ((t * ev k) * (y k) ^ 2)) ∂μ := by
    have hf_meas : Measurable (fun g : Fin d → ℝ => (b.repr (WithLp.toLp 2 g)).ofLp) :=
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.comp
        (b.repr.continuous.measurable.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable)
    have hF_meas : Measurable (fun y : Fin d → ℝ =>
        ∏ k : Fin d, ENNReal.ofReal (Real.exp ((t * ev k) * (y k) ^ 2))) :=
      Finset.measurable_prod _ fun k _ =>
        ((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).exp).ennreal_ofReal
    conv_rhs => rw [← hinv]
    rw [lintegral_map hF_meas hf_meas]
  have hprod_eval :
      ∫⁻ y : Fin d → ℝ, ∏ k : Fin d, ENNReal.ofReal (Real.exp ((t * ev k) * (y k) ^ 2)) ∂μ =
      ∏ k : Fin d, ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((t * ev k) * x ^ 2)) ∂gamma1 :=
    lintegral_pi_prod_eq_prod (fun k x => ENNReal.ofReal (Real.exp ((t * ev k) * x ^ 2)))
      (fun k => by fun_prop)
  rw [hrew, hpush, hprod_eval]
  have hbound_k : ∀ k : Fin d, |2 * t * ev k| ≤ δ / (1 + δ) := by
    intro k
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ht]
    have h1 : 2 * (δ / (2 * (1 + δ))) = δ / (1 + δ) := by
      have : 0 < 1 + δ := by linarith
      field_simp [ne_of_gt this]
    rw [h1]
    calc δ / (1 + δ) * |ev k| ≤ δ / (1 + δ) * 1 :=
          mul_le_mul_of_nonneg_left (hev_abs k) (by positivity)
      _ = δ / (1 + δ) := mul_one _
  have hlt1 : ∀ k : Fin d, |2 * t * ev k| < 1 := fun k => by
    have h1 := hbound_k k
    have h2 : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have htevk : ∀ k : Fin d, t * ev k < 1 / 2 := fun k => by
    have := (abs_lt.mp (hlt1 k)).2
    linarith
  simp_rw [fun k => lintegral_exp_quad_gamma1 (t * ev k) (htevk k)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_pos : ∀ k : Fin d, 0 < 1 - 2 * (t * ev k) := fun k => by linarith [htevk k]
  have hprod_eq : ∏ k : Fin d, 1 / Real.sqrt (1 - 2 * (t * ev k)) =
      Real.exp (∑ k : Fin d, -(1 / 2 : ℝ) * Real.log (1 - 2 * (t * ev k))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpos := hprod_pos k
    have h1 : -(1 / 2 : ℝ) * Real.log (1 - 2 * (t * ev k)) = Real.log (1 / Real.sqrt (1 - 2 * (t * ev k))) := by
      rw [one_div (Real.sqrt _), Real.log_inv, Real.log_sqrt (le_of_lt hpos)]; ring
    rw [h1, Real.exp_log (by positivity)]
  rw [hprod_eq]
  refine Real.exp_le_exp.mpr ?_
  calc ∑ k : Fin d, -(1 / 2 : ℝ) * Real.log (1 - 2 * (t * ev k))
      ≤ ∑ k : Fin d, ((2 * t * ev k) / 2 + (2 * t * ev k) ^ 2 / (4 * (1 - |2 * t * ev k|))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := neg_half_log_one_sub_le (2 * t * ev k) (hlt1 k)
        simpa [mul_assoc] using h
    _ ≤ ∑ k : Fin d, (t * ev k + t ^ 2 * (1 + δ) * (ev k) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1m : 1 / (1 + δ) ≤ 1 - |2 * t * ev k| := by
          have h1 := hbound_k k
          have h2 : 1 - δ / (1 + δ) = 1 / (1 + δ) := by
            have : 0 < 1 + δ := by linarith
            field_simp [ne_of_gt this]; ring
          linarith
        have hdiv : (2 * t * ev k) ^ 2 / (4 * (1 - |2 * t * ev k|)) ≤
            (2 * t * ev k) ^ 2 / (4 * (1 / (1 + δ))) := by
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hsimp : (2 * t * ev k) ^ 2 / (4 * (1 / (1 + δ))) = t ^ 2 * (1 + δ) * (ev k) ^ 2 := by
          have : 0 < 1 + δ := by linarith
          field_simp [ne_of_gt this]; ring
        linarith
    _ = t * (∑ k : Fin d, ev k) + t ^ 2 * (1 + δ) * (∑ k : Fin d, (ev k) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ t ^ 2 * (1 + δ) := by
        rw [htr0, mul_zero, zero_add]
        exact mul_le_of_le_one_right (by positivity) hev_sq

private lemma psi_none_le {m d : ℕ} (v : E d) (δ : ℝ) (hv : ‖v‖ = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (positive : Bool) :
    psi (m := m) v δ (fun _ => none) positive ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * δ ^ 2 / 8)) := by
  by_cases hm : m = 0
  · subst hm
    have hprob : IsProbabilityMeasure (gaussianCoordinates 0 d) := by
      unfold gaussianCoordinates; infer_instance
    unfold psi lambda
    simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let t : ℝ := if positive then δ / (2 * (1 + δ)) else -(δ / (2 * (1 + δ)))
  have ht_abs : |t| = δ / (2 * (1 + δ)) := by
    dsimp only [t]; split_ifs <;> simp [abs_of_pos (by positivity : 0 < δ / (2 * (1 + δ)))]
  have hlam_div : (if positive then lambda m δ else -lambda m δ) * (m : ℝ)⁻¹ = t := by
    dsimp only [t]; unfold lambda
    split_ifs <;> field_simp [ne_of_gt hm_pos, ne_of_gt (show 0 < 1 + δ by linarith)]
  -- Curry Fin m × Fin d → ℝ into Fin m → (Fin d → ℝ)
  let curryEquiv : (Fin m → (Fin d → ℝ)) ≃ᵐ (Fin m × Fin d → ℝ) :=
    MeasurableEquiv.curry (Fin m) (Fin d) ℝ |>.symm
  let μrow : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gamma1
  have : IsProbabilityMeasure μrow := by dsimp [μrow]; infer_instance
  have hcurry_map : (Measure.pi fun _ : Fin m => μrow).map curryEquiv = gaussianCoordinates m d := by
    unfold gaussianCoordinates
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply curryEquiv.measurable (MeasurableSet.univ_pi hs)]
    have hpre : curryEquiv ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin d => s (i, j))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, curryEquiv]
      constructor
      · intro h i j; exact h (i, j)
      · intro h ⟨i, j⟩; exact h i j
    rw [hpre, Measure.pi_pi]
    simp_rw [μrow, Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  unfold psi
  have hmeas_psi : Measurable (fun g : Fin m × Fin d → ℝ =>
      ENNReal.ofReal (Real.exp (-lambda m δ * δ +
        (if positive then lambda m δ else -lambda m δ) *
          quadratic v (fillSigns (fun _ => none) g)))) := by
    unfold quadratic fillSigns
    fun_prop
  rw [← hcurry_map, lintegral_map hmeas_psi curryEquiv.measurable]
  have hrew : (fun f : Fin m → (Fin d → ℝ) =>
      ENNReal.ofReal (Real.exp (-lambda m δ * δ +
        (if positive then lambda m δ else -lambda m δ) *
          quadratic v (fillSigns (fun _ => none) (curryEquiv f))))) =
      fun f => ENNReal.ofReal (Real.exp (-lambda m δ * δ)) *
        ∏ i : Fin m, ENNReal.ofReal (Real.exp (t * ((∑ j : Fin d, v j * f i j) ^ 2 -
          ∑ j : Fin d, (v j) ^ 2 * (f i j) ^ 2))) := by
    ext f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => le_of_lt (Real.exp_pos _)),
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_sum, ← Real.exp_add]
    congr 2
    unfold quadratic fillSigns
    simp only [← Finset.mul_sum]
    have hcur : ∀ i j, curryEquiv f (i, j) = f i j := fun _ _ => rfl
    simp_rw [hcur]
    have hmul : (if positive then lambda m δ else -lambda m δ) * ((m : ℝ)⁻¹ *
        ∑ i : Fin m, ((∑ j : Fin d, v j * f i j) ^ 2 - ∑ j : Fin d, v j ^ 2 * f i j ^ 2)) =
        t * ∑ i : Fin m, ((∑ j : Fin d, v j * f i j) ^ 2 - ∑ j : Fin d, v j ^ 2 * f i j ^ 2) := by
      rw [← mul_assoc, hlam_div]
    rw [hmul]
  rw [hrew, lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => by fun_prop)]
  -- Factor product of m i.i.d. row integrals
  have hprod_m : ∀ (k : ℕ) (F : (Fin d → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ f : Fin k → (Fin d → ℝ), ∏ i : Fin k, F (f i) ∂(Measure.pi fun _ : Fin k => μrow) =
        (∫⁻ g : Fin d → ℝ, F g ∂μrow) ^ k := by
    intro k F hF
    induction k with
    | zero =>
      have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μrow) := inferInstance
      simp
    | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin d → ℝ) 0
      let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μrow) 0
      have hsplit : ∀ f : Fin (k + 1) → (Fin d → ℝ), ∏ i : Fin (k + 1), F (f i) =
          (fun p : (Fin d → ℝ) × (Fin k → (Fin d → ℝ)) => F p.1 * ∏ j : Fin k, F (p.2 j)) (e f) := by
        intro f; rw [Fin.prod_univ_succ]; rfl
      have hmp := mp.lintegral_comp_emb e.measurableEmbedding
        (fun p : (Fin d → ℝ) × (Fin k → (Fin d → ℝ)) => F p.1 * ∏ j : Fin k, F (p.2 j))
      dsimp only [e] at hsplit hmp
      simp_rw [hsplit]
      rw [hmp]
      have hg_meas : Measurable (fun y : Fin k → (Fin d → ℝ) => ∏ j : Fin k, F (y j)) :=
        Finset.measurable_prod _ fun j _ => hF.comp (measurable_pi_apply j)
      rw [lintegral_prod_mul (f := F) (g := fun y : Fin k → (Fin d → ℝ) => ∏ j : Fin k, F (y j))
        hF.aemeasurable hg_meas.aemeasurable, ih, pow_succ']
  let Frow : (Fin d → ℝ) → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (Real.exp (t * ((∑ j : Fin d, v j * g j) ^ 2 - ∑ j : Fin d, (v j) ^ 2 * (g j) ^ 2)))
  have hprod_eval :
      ∫⁻ f : Fin m → (Fin d → ℝ), ∏ i : Fin m, Frow (f i) ∂(Measure.pi fun _ : Fin m => μrow) =
      (∫⁻ g : Fin d → ℝ, Frow g ∂μrow) ^ m :=
    hprod_m m Frow (by dsimp only [Frow]; fun_prop)
  change ENNReal.ofReal (Real.exp (-lambda m δ * δ)) *
      (∫⁻ f : Fin m → (Fin d → ℝ), ∏ i : Fin m, Frow (f i) ∂(Measure.pi fun _ : Fin m => μrow)) ≤ _
  rw [hprod_eval]
  have hrow := row_mgf_le v hv t δ hδ hδ1 ht_abs
  calc ENNReal.ofReal (Real.exp (-lambda m δ * δ)) *
        (∫⁻ g : Fin d → ℝ, Frow g ∂μrow) ^ m
      ≤ ENNReal.ofReal (Real.exp (-lambda m δ * δ)) *
          (ENNReal.ofReal (Real.exp (t ^ 2 * (1 + δ)))) ^ m := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-lambda m δ * δ + (m : ℝ) * (t ^ 2 * (1 + δ)))) := by
        rw [← ENNReal.ofReal_pow (le_of_lt (Real.exp_pos _)), ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
          ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * δ ^ 2 / 8)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ht2 : t ^ 2 = (δ / (2 * (1 + δ))) ^ 2 := by rw [← sq_abs, ht_abs]
        rw [ht2]
        unfold lambda
        have h1pd : 0 < 1 + δ := by linarith
        have hcalc : -((m : ℝ) * δ / (2 * (1 + δ))) * δ +
            (m : ℝ) * ((δ / (2 * (1 + δ))) ^ 2 * (1 + δ)) =
            -((m : ℝ) * δ ^ 2 / (4 * (1 + δ))) := by
          field_simp [ne_of_gt h1pd]; ring
        rw [hcalc]
        have hle : (m : ℝ) * δ ^ 2 / 8 ≤ (m : ℝ) * δ ^ 2 / (4 * (1 + δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith

end DetTerminalEmbedding1373.Real

theorem solution {L m d : ℕ} (v : Fin L → DetTerminalEmbedding1373.Real.E d) (δ : Fin L → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hδ : ∀ j, 0 < δ j ∧ δ j ≤ 1)
    (hbudget : DetTerminalEmbedding1373.Real.TestBudget m δ) :
    DetTerminalEmbedding1373.Real.totalPotential (m := m) v δ (fun _ => none) < (1 / 2 : ℝ≥0∞) := by
  unfold DetTerminalEmbedding1373.Real.totalPotential
  calc ∑ j : Fin L, (DetTerminalEmbedding1373.Real.psi (v j) (δ j) (fun _ => none) true +
        DetTerminalEmbedding1373.Real.psi (v j) (δ j) (fun _ => none) false)
      ≤ ∑ j : Fin L, (ENNReal.ofReal (Real.exp (-(m : ℝ) * (δ j) ^ 2 / 8)) +
          ENNReal.ofReal (Real.exp (-(m : ℝ) * (δ j) ^ 2 / 8))) := by
        refine Finset.sum_le_sum fun j _ => add_le_add
          (DetTerminalEmbedding1373.Real.psi_none_le (v j) (δ j) (hv j) (hδ j).1 (hδ j).2 true)
          (DetTerminalEmbedding1373.Real.psi_none_le (v j) (δ j) (hv j) (hδ j).1 (hδ j).2 false)
    _ = ENNReal.ofReal (∑ j : Fin L, 2 * Real.exp (-(m : ℝ) * (δ j) ^ 2 / 8)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))]
        congr 1; ring
    _ < ENNReal.ofReal (1 / 2 : ℝ) :=
        ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hbudget
    _ = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
