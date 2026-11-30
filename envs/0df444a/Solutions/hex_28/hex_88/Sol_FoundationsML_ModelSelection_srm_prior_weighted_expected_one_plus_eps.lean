-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_prior_weighted_expected_one_plus_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:15:34.600437+00:00
-- url     : https://prove2.me/submissions/e5c8c5ed-b730-47d6-91ec-5509741a7d48

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.SEEAux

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

/-- Generalized exponential moment: if `exp(−t a) ≤ 1 − t`, then `E exp(m t (R − a R̂)) ≤ 1`. -/
lemma mgf_gen_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (hta : Real.exp (-(t * a)) ≤ 1 - t) :
    ∫ S, Real.exp ((m * t : ℝ) * (GeneralizationError D c h - a * EmpiricalError S c h))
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
  set u : ℝ := -(t * a) with hu
  have hmgf1 : ∀ i, mgf (Z i) μ u ≤ Real.exp (R * (Real.exp u - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (u * f x) = 1 + (Real.exp u - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ u = 1 + (Real.exp u - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (u * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp u - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ u ≤ Real.exp (m * (R * (Real.exp u - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ u ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp u - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h)) =
      Real.exp (m * t * R) * Real.exp (u * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf, hu]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (u * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ u := rfl
  rw [h1]
  calc Real.exp (m * t * R) * mgf (∑ i : Fin m, Z i) μ u
      ≤ Real.exp (m * t * R) * Real.exp (m * (R * (Real.exp u - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * t * R + m * (R * (Real.exp u - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp u - 1 + t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by rw [hu]; linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Tail: `P[R − a R̂ ≥ s] ≤ exp(−m t s)` when `exp(−t a) ≤ 1 − t`, `t > 0`. -/
lemma tail_gen {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hta : Real.exp (-(t * a)) ≤ 1 - t) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ GeneralizationError D c h - a * EmpiricalError S c h} ≤
      Real.exp (-(m * t * s)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m * t : ℝ) * R))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).1
    have hmt : (0 : ℝ) ≤ m * t := by positivity
    have : 0 ≤ a * EmpiricalError S c h := mul_nonneg ha this
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m * t : ℝ) * s))
  have h1 := mgf_gen_le_one D c h hA m hm t a hta
  have hsub : {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ⊆
      {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ≤
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m * t : ℝ) * s) *
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * t * s)) := by
    set P := μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t * s) + (m * t : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P)
        ≤ Real.exp (-(m * t * s)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t * s)) := mul_one _
  exact h2.trans h4

/-- `exp(−x) ≤ 1 − x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hd : ∀ y, HasDerivAt f (-1 + y + Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + y) y := by
      have := ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      have := (hasDerivAt_neg y).exp
      exact this.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun y _ => (hd y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have := Real.add_one_le_exp (-y)
      linarith
  have := hmono (Set.self_mem_Ici) hx hx
  simp only [f] at this
  simp at this
  linarith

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

end FoundationsML.ModelSelection.SEEAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SEEAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel) (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + (1 + ε) * Real.log (1 / w (sel S)) / (2 * ε * m) ≤
        EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) / (2 * ε * m))
    (i : ℕ) (hi : 0 < w i) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (1 + ε) * GeneralizationError D c (h i) +
        (1 + ε) ^ 2 * Real.log (1 / w i) / (2 * ε * m) := by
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
  set a : ℝ := 1 + ε with ha
  have ha0 : 0 < a := by positivity
  set τ : ℝ := 2 * ε / a ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hta : Real.exp (-(τ * a)) ≤ 1 - τ := by
    have h1 := exp_neg_le_quad (τ * a) (by positivity)
    have e : 1 - τ * a + (τ * a) ^ 2 / 2 = 1 - τ := by
      rw [hτ, ha]; field_simp; ring
    linarith
  set t : ℝ := m * τ with ht
  have ht0 : 0 < t := by positivity
  set p : ℝ := a ^ 2 * Real.log (1 / w i) / (2 * ε * m) with hp
  have hRsel_m : Measurable (fun S => R (sel S)) :=
    (Measurable.of_discrete (f := R)).comp hsel_meas
  set W : (Fin m → X) → ℝ := fun S => R (sel S) - a * E i S - p with hW
  have hWm : Measurable W := (hRsel_m.sub ((hEm i).const_mul a)).sub measurable_const
  have hWb : ∀ S, |W S| ≤ 1 + a + |p| := by
    intro S
    have h1 := hR01 (sel S); have h2 := hEb i S
    have h3 := abs_nonneg p; have h4 := le_abs_self p; have h5 := neg_abs_le p
    have h6 : 0 ≤ a * E i S := mul_nonneg ha0.le h2.1
    have h7 : a * E i S ≤ a := by nlinarith
    rw [abs_le]; constructor <;> simp only [hW] <;> linarith
  have hWint : Integrable W μ := by
    refine Integrable.of_bound hWm.aestronglyMeasurable (1 + a + |p|)
      (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs]; exact hWb S
  have hexpWint : Integrable (fun S => Real.exp (t * W S)) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (t * (1 + a + |p|)))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left (abs_le.1 (hWb S)).2 ht0.le
  set Yd : ℕ → (Fin m → X) → ℝ := fun j S => R j - a * E j S with hYd
  have hpt : ∀ S, Real.exp (t * W S) ≤ w (sel S) * Real.exp (t * Yd (sel S) S) := by
    intro S
    have hk := hsel0 S
    have h3 := hopt S i hi
    have hlog : Real.log (1 / w (sel S)) = - Real.log (w (sel S)) := by
      rw [one_div, Real.log_inv]
    have hscale : t * a * (a / (2 * ε * m)) = 1 := by
      rw [ht, hτ]; field_simp
    have h3' : t * a * E (sel S) S + Real.log (1 / w (sel S)) ≤
        t * a * E i S + Real.log (1 / w i) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t * a by positivity)
      have e1 : t * a * (EmpiricalError S c (h (sel S)) + (1 + ε) * Real.log (1 / w (sel S)) /
          (2 * ε * m)) = t * a * E (sel S) S + (t * a * (a / (2 * ε * m))) *
            Real.log (1 / w (sel S)) := by simp only [hE, ha]; ring
      have e2 : t * a * (EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) /
          (2 * ε * m)) = t * a * E i S + (t * a * (a / (2 * ε * m))) * Real.log (1 / w i) := by
        simp only [hE, ha]; ring
      rw [e1, e2, hscale, one_mul, one_mul] at this
      exact this
    have htp : t * p = Real.log (1 / w i) := by
      rw [hp, ht, hτ]; field_simp
    calc Real.exp (t * W S) ≤ Real.exp (t * Yd (sel S) S + Real.log (w (sel S))) := by
          apply Real.exp_le_exp.2
          have e3 : t * W S = t * R (sel S) - t * a * E i S - t * p := by simp only [hW]; ring
          have e4 : t * Yd (sel S) S = t * R (sel S) - t * a * E (sel S) S := by
            simp only [hYd]; ring
          rw [e3, e4, htp]
          rw [hlog] at h3'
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
    have : 0 ≤ a * E j S := mul_nonneg ha0.le (hEb j S).1
    simp only [hYd]; linarith [hR01 j]
  have hYdexp_m : ∀ j, Measurable (fun S => Real.exp (t * Yd j S)) := by
    intro j; have := hEm j; fun_prop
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
          have h1 := mgf_gen_le_one D c (h j) (hA j) m hm τ a hta
          have h2 : ∫ S, Real.exp (t * Yd j S) ∂μ ≤ 1 := h1
          nlinarith [hw0 j]
      _ = ENNReal.ofReal (∑' j, w j) := (ENNReal.ofReal_tsum_of_nonneg hw0 hws).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.2 hw1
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
  have hdecomp : (fun S => R (sel S)) = fun S => W S + (a * E i S + p) := by
    funext S; simp only [hW]; ring
  calc ∫ S, GeneralizationError D c (h (sel S)) ∂μ = ∫ S, R (sel S) ∂μ := rfl
    _ = ∫ S, (W S + (a * E i S + p)) ∂μ := by rw [hdecomp]
    _ = ∫ S, W S ∂μ + (a * R i + p) := by
        have hI2 : Integrable (fun S => a * E i S + p) μ :=
          ((hEint i).const_mul a).add (integrable_const p)
        have i1 : ∫ S, (a * E i S + p) ∂μ = a * R i + p := by
          rw [integral_add ((hEint i).const_mul a) (integrable_const _), integral_const_mul,
            integral_const]
          have := emp_mean D c (h i) (hA i) m hm
          simp only [hE, hR] at this ⊢
          rw [this]; simp
        rw [integral_add hWint hI2, i1]
    _ ≤ a * R i + p := by linarith
    _ = (1 + ε) * GeneralizationError D c (h i) +
        (1 + ε) ^ 2 * Real.log (1 / w i) / (2 * ε * m) := by
        simp only [hR, hp, ha]
