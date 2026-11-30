-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_prior_weighted_expected_fast_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:35.340889+00:00
-- url     : https://prove2.me/submissions/13669a21-4df4-40ab-9f3d-14d5f0d74863

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.SREAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_mem01 {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ (fun i _ => ?_)) _
  exact (measurable_one.indicator hA).comp (measurable_pi_apply i)

lemma coord_integral {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (f : X → ℝ) (hf : Measurable f) (i : Fin m) :
    ∫ S, f (S i) ∂(Measure.pi (fun _ : Fin m => D)) = ∫ x, f x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin m => D) i
  have e := integral_map (μ := Measure.pi (fun _ : Fin m => D))
    (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at e
  exact e.symm

/-- The key exponential moment: `E exp((m/2)(R − 2R̂)) ≤ 1`. -/
lemma mgf_two_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, Real.exp ((m / 2 : ℝ) * (GeneralizationError D c h - 2 * EmpiricalError S c h))
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ 1 := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  have hmgf1 : ∀ i, mgf (Z i) μ (-1) ≤ Real.exp (R * (Real.exp (-1) - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (-1 * f x) = 1 + (Real.exp (-1) - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ (-1) = 1 + (Real.exp (-1) - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (-1 * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp (-1) - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ (-1) ≤ Real.exp (m * (R * (Real.exp (-1) - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ (-1) ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp (-1) - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m / 2 : ℝ) * (R - 2 * EmpiricalError S c h)) =
      Real.exp (m * R / 2) * Real.exp (-1 * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (-1 * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ (-1) := rfl
  rw [h1]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  calc Real.exp (m * R / 2) * mgf (∑ i : Fin m, Z i) μ (-1)
      ≤ Real.exp (m * R / 2) * Real.exp (m * (R * (Real.exp (-1) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * R / 2 + m * (R * (Real.exp (-1) - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp (-1) - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero


lemma emp_mean {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, EmpiricalError S c h ∂(Measure.pi (fun _ : Fin m => D)) = GeneralizationError D c h := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have : (fun S => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  have hci : ∀ i : Fin m,
      ∫ S, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i) ∂μ = GeneralizationError D c h := by
    intro i
    rw [coord_integral D _ (measurable_one.indicator hA) i, integral_indicator_one hA]
    rfl
  rw [this, integral_div, integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun i _ => hci i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    exact ((integrable_const (1 : ℝ)).indicator hA).comp_measurable
      (measurable_pi_apply i) |>.congr (Filter.Eventually.of_forall (fun _ => rfl))

end FoundationsML.ModelSelection.SREAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SREAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel)
    (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + Real.log (1 / w (sel S)) / m ≤
        EmpiricalError S c (h i) + Real.log (1 / w i) / m)
    (i : ℕ) (hi : 0 < w i) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * GeneralizationError D c (h i) + 2 * Real.log (1 / w i) / m := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R : ℕ → ℝ := fun j => GeneralizationError D c (h j) with hR
  set E : ℕ → (Fin m → X) → ℝ := fun j S => EmpiricalError S c (h j) with hE
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hEm : ∀ j, Measurable (E j) := fun j => emp_meas c (h j) (hA j) m
  have hEb : ∀ j S, 0 ≤ E j S ∧ E j S ≤ 1 := fun j S => emp_mem01 S c (h j)
  have hR01 : ∀ j, 0 ≤ R j ∧ R j ≤ 1 := by
    intro j
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hEint : ∀ j, Integrable (E j) μ := by
    intro j
    refine Integrable.of_bound (hEm j).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hEb j S]
  set p : ℝ := Real.log (1 / w i) / m with hp
  set t : ℝ := m / 2 with ht
  have ht0 : 0 < t := by positivity
  have hRsel_m : Measurable (fun S => R (sel S)) :=
    (Measurable.of_discrete (f := R)).comp hsel_meas
  set W : (Fin m → X) → ℝ := fun S => R (sel S) - 2 * E i S - 2 * p with hW
  have hWm : Measurable W := (hRsel_m.sub ((hEm i).const_mul 2)).sub measurable_const
  have hWb : ∀ S, |W S| ≤ 3 + 2 * |p| := by
    intro S
    have h1 := hR01 (sel S); have h2 := hEb i S
    have h3 := abs_nonneg p; have h4 := le_abs_self p; have h5 := neg_abs_le p
    rw [abs_le]; constructor <;> simp only [hW] <;> linarith
  have hWint : Integrable W μ := by
    refine Integrable.of_bound hWm.aestronglyMeasurable (3 + 2 * |p|)
      (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs]; exact hWb S
  have hexpWint : Integrable (fun S => Real.exp (t * W S)) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (t * (3 + 2 * |p|)))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left (abs_le.1 (hWb S)).2 ht0.le
  set Yd : ℕ → (Fin m → X) → ℝ := fun j S => R j - 2 * E j S with hYd
  -- pointwise domination by the selected term
  have hpt : ∀ S, Real.exp (t * W S) ≤ w (sel S) * Real.exp (t * Yd (sel S) S) := by
    intro S
    have hk := hsel0 S
    have h3 := hopt S i hi
    have hlog : Real.log (1 / w (sel S)) = - Real.log (w (sel S)) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at h3
    have h3' : (m : ℝ) * E (sel S) S - Real.log (w (sel S)) ≤ m * E i S + Real.log (1 / w i) := by
      have := mul_le_mul_of_nonneg_left h3 hmr.le
      have e1 : (m : ℝ) * (EmpiricalError S c (h (sel S)) + -Real.log (w (sel S)) / m) =
          m * E (sel S) S - Real.log (w (sel S)) := by simp only [hE]; field_simp; ring
      have e2 : (m : ℝ) * (EmpiricalError S c (h i) + Real.log (1 / w i) / m) =
          m * E i S + Real.log (1 / w i) := by simp only [hE]; field_simp
      linarith
    calc Real.exp (t * W S) ≤ Real.exp (t * Yd (sel S) S + Real.log (w (sel S))) := by
          apply Real.exp_le_exp.2
          simp only [hW, hYd, ht, hp]
          have e3 : (m : ℝ) / 2 * (R (sel S) - 2 * E i S - 2 * (Real.log (1 / w i) / m)) =
              m / 2 * R (sel S) - m * E i S - Real.log (1 / w i) := by field_simp
          have e4 : (m : ℝ) / 2 * (R (sel S) - 2 * E (sel S) S) =
              m / 2 * R (sel S) - m * E (sel S) S := by ring
          rw [e3, e4]
          linarith
      _ = w (sel S) * Real.exp (t * Yd (sel S) S) := by
          rw [Real.exp_add, Real.exp_log hk, mul_comm]
  have hYdexp_int : ∀ j, Integrable (fun S => Real.exp (t * Yd j S)) μ := by
    intro j
    refine Integrable.of_bound (by fun_prop) (Real.exp (t * 1)) (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ ht0.le
    simp only [hYd]; linarith [hEb j S, hR01 j]
  have hYdexp_m : ∀ j, Measurable (fun S => Real.exp (t * Yd j S)) := by
    intro j; have := hEm j; fun_prop
  -- exponential moment of W is at most one
  have hexpW : ∫ S, Real.exp (t * W S) ∂μ ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ofReal_integral_eq_lintegral_ofReal hexpWint
      (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le))]
    calc ∫⁻ S, ENNReal.ofReal (Real.exp (t * W S)) ∂μ
        ≤ ∫⁻ S, ∑' j, ENNReal.ofReal (w j * Real.exp (t * Yd j S)) ∂μ := by
          apply lintegral_mono; intro S
          exact (ENNReal.ofReal_le_ofReal (hpt S)).trans
            (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (w j * Real.exp (t * Yd j S))) (sel S))
      _ = ∑' j, ∫⁻ S, ENNReal.ofReal (w j * Real.exp (t * Yd j S)) ∂μ := by
          apply lintegral_tsum
          intro j
          exact (ENNReal.measurable_ofReal.comp ((hYdexp_m j).const_mul (w j))).aemeasurable
      _ ≤ ∑' j, ENNReal.ofReal (w j) := by
          apply ENNReal.tsum_le_tsum; intro j
          rw [← ofReal_integral_eq_lintegral_ofReal ((hYdexp_int j).const_mul (w j))
            (Filter.Eventually.of_forall (fun S => mul_nonneg (hw0 j) (Real.exp_pos _).le))]
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          have h1 := mgf_two_le_one D c (h j) (hA j) m hm
          have h2 : ∫ S, Real.exp (t * Yd j S) ∂μ ≤ 1 := h1
          nlinarith [hw0 j]
      _ = ENNReal.ofReal (∑' j, w j) := (ENNReal.ofReal_tsum_of_nonneg hw0 hws).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.2 hw1
  -- Jensen
  have hJ : Real.exp (∫ S, t * W S ∂μ) ≤ ∫ S, Real.exp (t * W S) ∂μ :=
    convexOn_exp.map_integral_le (s := Set.univ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
      (hWint.const_mul t) hexpWint
  have hEW : ∫ S, W S ∂μ ≤ 0 := by
    have h1 := hJ.trans hexpW
    rw [integral_const_mul] at h1
    have h2 : t * ∫ S, W S ∂μ ≤ 0 := by
      by_contra hc
      push_neg at hc
      have := Real.one_lt_exp_iff.2 hc
      linarith
    by_contra hc; push_neg at hc
    have := mul_pos ht0 hc
    linarith
  have hRsel_int : Integrable (fun S => R (sel S)) μ := by
    refine Integrable.of_bound hRsel_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (sel S)]
  have hdecomp : (fun S => R (sel S)) = fun S => W S + (2 * E i S + 2 * p) := by
    funext S; simp only [hW]; ring
  calc ∫ S, GeneralizationError D c (h (sel S)) ∂μ = ∫ S, R (sel S) ∂μ := rfl
    _ = ∫ S, (W S + (2 * E i S + 2 * p)) ∂μ := by rw [hdecomp]
    _ = ∫ S, W S ∂μ + (2 * R i + 2 * p) := by
        have hI2 : Integrable (fun S => 2 * E i S + 2 * p) μ :=
          ((hEint i).const_mul 2).add (integrable_const (2 * p))
        have i1 : ∫ S, (2 * E i S + 2 * p) ∂μ = 2 * R i + 2 * p := by
          rw [integral_add ((hEint i).const_mul 2) (integrable_const _), integral_const_mul,
            integral_const]
          have := emp_mean D c (h i) (hA i) m hm
          simp only [hE, hR] at this ⊢
          rw [this]; simp
        rw [integral_add hWint hI2, i1]
    _ ≤ 2 * R i + 2 * p := by linarith
    _ = 2 * GeneralizationError D c (h i) + 2 * Real.log (1 / w i) / m := by
        simp only [hR, hp]; ring
