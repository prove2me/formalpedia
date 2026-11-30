-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_min_validation_error_optimism
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:02.316501+00:00
-- url     : https://prove2.me/submissions/4a286198-7f91-4b42-839c-8b2db90c50a6

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.OPTAux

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

/-- Sub-Gaussian MGF bound for the deviation `R(h) − R̂_S(h)`. -/
lemma mgf_dev_le {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ∫ S, Real.exp (t * (GeneralizationError D c h - EmpiricalError S c h))
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ Real.exp (t ^ 2 / (8 * m)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => R - f (S i) with hZ
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Z i) (1 / 4) μ := by
    intro i _
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun S : Fin m → X => f (S i))
      (a := 0) (b := 1) (hfm.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall (fun S => hf01 (S i)))
    have hE : μ[fun S : Fin m → X => f (S i)] = R := by
      rw [coord_integral D f hfm i, hRf]
    rw [hE] at h1
    have h2 := h1.neg
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      ext; simp; norm_num
    rw [hc] at h2
    convert h2 using 1
    funext S; simp [hZ]
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => R - f x)
      (fun _ => (measurable_const.sub hfm).aemeasurable)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hsub
  have hmgf := hsum.mgf_le (t / m)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmgf
  have hdev : ∀ S : Fin m → X, t * (R - EmpiricalError S c h) =
      t / m * ∑ i : Fin m, Z i S := by
    intro S
    rw [emp_eq_ind]
    simp only [hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl
  simp_rw [hdev]
  have hlhs : ∫ S, Real.exp (t / m * ∑ i : Fin m, Z i S) ∂μ =
      mgf (fun S => ∑ i : Fin m, Z i S) μ (t / m) := rfl
  rw [hlhs]
  refine hmgf.trans (le_of_eq ?_)
  congr 1
  push_cast
  field_simp
  ring

end FoundationsML.ModelSelection.OPTAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.OPTAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    0 ≤ (⨅ j, GeneralizationError D c (g j)) -
        ∫ S, (⨅ j, EmpiricalError S c (g j)) ∂(Measure.pi (fun _ : Fin m => D)) ∧
    (⨅ j, GeneralizationError D c (g j)) -
        ∫ S, (⨅ j, EmpiricalError S c (g j)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      Real.sqrt (Real.log K / (2 * m)) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R : Fin K → ℝ := fun j => GeneralizationError D c (g j) with hR
  set E : Fin K → (Fin m → X) → ℝ := fun j S => EmpiricalError S c (g j) with hE
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hEm : ∀ j, Measurable (E j) := fun j => emp_meas c (g j) (hA j) m
  have hEb : ∀ j S, 0 ≤ E j S ∧ E j S ≤ 1 := fun j S => emp_mem01 S c (g j)
  have hEint : ∀ j, Integrable (E j) μ := by
    intro j
    refine Integrable.of_bound (hEm j).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hEb j S]
  -- E[R̂] = R
  have hEmean : ∀ j, ∫ S, E j S ∂μ = R j := by
    intro j
    have : (fun S => E j S) = fun S =>
        (∑ i : Fin m, {x | g j x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
      funext S; exact emp_eq_ind S c (g j)
    have hci : ∀ i : Fin m,
        ∫ S, {x | g j x ≠ c x}.indicator (1 : X → ℝ) (S i) ∂μ = R j := by
      intro i
      rw [coord_integral D _ (measurable_one.indicator (hA j)) i, integral_indicator_one (hA j)]
      rfl
    rw [this, integral_div, integral_finsetSum]
    · rw [Finset.sum_congr rfl (fun i _ => hci i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro i _
      exact ((integrable_const (1 : ℝ)).indicator (hA j)).comp_measurable
        (measurable_pi_apply i) |>.congr (Filter.Eventually.of_forall (fun _ => rfl))
  set Mn : (Fin m → X) → ℝ := fun S => ⨅ j, E j S with hMn
  have hMnm : Measurable Mn := Measurable.iInf hEm
  have hMn_le : ∀ j S, Mn S ≤ E j S := fun j S => ciInf_le (f := fun j => E j S) (Set.finite_range _).bddBelow j
  have hMn_nn : ∀ S, 0 ≤ Mn S := fun S => le_ciInf (fun j => (hEb j S).1)
  have hMnint : Integrable Mn μ := by
    refine Integrable.of_bound hMnm.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_of_nonneg (hMn_nn S)]
    exact (hMn_le ⟨0, hK⟩ S).trans (hEb _ S).2
  set Rmin := ⨅ j, R j with hRmin
  constructor
  · -- optimism: E[min R̂] ≤ min R
    have : ∫ S, Mn S ∂μ ≤ Rmin := by
      refine le_ciInf (fun j => ?_)
      rw [← hEmean j]
      exact integral_mono hMnint (hEint j) (fun S => hMn_le j S)
    show 0 ≤ Rmin - ∫ S, Mn S ∂μ
    linarith
  · -- deviations
    set Xd : Fin K → (Fin m → X) → ℝ := fun j S => R j - E j S with hXd
    set M : (Fin m → X) → ℝ := fun S => ⨆ j, Xd j S with hM
    have hXdm : ∀ j, Measurable (Xd j) := fun j => measurable_const.sub (hEm j)
    have hMm : Measurable M := Measurable.iSup hXdm
    have hR01 : ∀ j, 0 ≤ R j ∧ R j ≤ 1 := by
      intro j
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hXdb : ∀ j S, |Xd j S| ≤ 1 := by
      intro j S; rw [abs_le]; constructor <;> simp only [hXd] <;> linarith [hEb j S, hR01 j]
    have hle_M : ∀ j S, Xd j S ≤ M S := fun j S => le_ciSup (f := fun j => Xd j S) (Set.finite_range _).bddAbove j
    have hMb : ∀ S, |M S| ≤ 1 := by
      intro S
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => Xd j S)
      simp only [hM]; rw [← hj]; exact hXdb j S
    have hMint : Integrable M μ := by
      refine Integrable.of_bound hMm.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
      intro S; rw [Real.norm_eq_abs]; exact hMb S
    -- pointwise: Rmin - Mn ≤ M
    have hpt : ∀ S, Rmin - Mn S ≤ M S := by
      intro S
      obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => E j S)
      have h1 : Rmin ≤ R j := ciInf_le (Set.finite_range _).bddBelow j
      have h2 : Mn S = E j S := hj.symm
      have h3 := hle_M j S
      simp only [hXd] at h3
      linarith
    have hstep : Rmin - ∫ S, Mn S ∂μ ≤ ∫ S, M S ∂μ := by
      have : Rmin - ∫ S, Mn S ∂μ = ∫ S, (Rmin - Mn S) ∂μ := by
        rw [integral_sub (integrable_const _) hMnint, integral_const]; simp
      rw [this]
      exact integral_mono ((integrable_const _).sub hMnint) hMint hpt
    refine hstep.trans ?_
    -- bound E[M]
    rcases Nat.lt_or_ge 1 K with hK2 | hK1
    · -- K ≥ 2
      set L := Real.log K with hL
      have hL0 : 0 < L := Real.log_pos (by exact_mod_cast hK2)
      set t := Real.sqrt (8 * m * L) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
      have ht2 : t ^ 2 = 8 * m * L := Real.sq_sqrt (by positivity)
      -- Jensen
      have hJ : Real.exp (∫ S, t * M S ∂μ) ≤ ∫ S, Real.exp (t * M S) ∂μ := by
        have hgi : Integrable (Real.exp ∘ fun S => t * M S) μ := by
          refine Integrable.of_bound (by fun_prop) (Real.exp t)
            (Filter.Eventually.of_forall ?_)
          intro S
          simp only [Function.comp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.2
          have := (abs_le.1 (hMb S)).2
          nlinarith
        exact (convexOn_exp.map_integral_le (s := Set.univ) Real.continuous_exp.continuousOn
          isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
          (hMint.const_mul t) hgi)
      -- exp(tM) ≤ Σ exp(t X_j)
      have hsumexp : ∀ S, Real.exp (t * M S) ≤ ∑ j, Real.exp (t * Xd j S) := by
        intro S
        obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => Xd j S)
        have : M S = Xd j S := hj.symm
        rw [this]
        exact Finset.single_le_sum (f := fun j => Real.exp (t * Xd j S))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      have hexpint : ∀ j, Integrable (fun S => Real.exp (t * Xd j S)) μ := by
        intro j
        refine Integrable.of_bound (by fun_prop) (Real.exp t) (Filter.Eventually.of_forall ?_)
        intro S
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        have := (abs_le.1 (hXdb j S)).2
        nlinarith
      have hbound : ∫ S, Real.exp (t * M S) ∂μ ≤ K * Real.exp (t ^ 2 / (8 * m)) := by
        have hMexpint : Integrable (fun S => Real.exp (t * M S)) μ := by
          refine Integrable.of_bound (by fun_prop) (Real.exp t) (Filter.Eventually.of_forall ?_)
          intro S
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.2
          have := (abs_le.1 (hMb S)).2
          nlinarith
        calc ∫ S, Real.exp (t * M S) ∂μ ≤ ∫ S, ∑ j, Real.exp (t * Xd j S) ∂μ :=
              integral_mono hMexpint (integrable_finset_sum _ (fun j _ => hexpint j)) hsumexp
          _ = ∑ j, ∫ S, Real.exp (t * Xd j S) ∂μ :=
              integral_finset_sum _ (fun j _ => hexpint j)
          _ ≤ ∑ _j : Fin K, Real.exp (t ^ 2 / (8 * m)) := by
              apply Finset.sum_le_sum; intro j _
              exact mgf_dev_le D c (g j) (hA j) m hm t
          _ = K * Real.exp (t ^ 2 / (8 * m)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
      have hlog : t * ∫ S, M S ∂μ ≤ L + t ^ 2 / (8 * m) := by
        have h1 := hJ.trans hbound
        rw [integral_const_mul] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp, Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
        exact h2
      rw [ht2] at hlog
      have hval : 8 * (m : ℝ) * L / (8 * m) = L := by field_simp
      rw [hval] at hlog
      have hEM : ∫ S, M S ∂μ ≤ 2 * L / t := by
        rw [le_div_iff₀ ht0]; linarith
      have hsq : Real.sqrt (L / (2 * m)) = 2 * L / t := by
        rw [show L / (2 * m) = (2 * L / t) ^ 2 by
          rw [div_pow, ht2]; field_simp; ring]
        exact Real.sqrt_sq (by positivity)
      rw [hsq]; exact hEM
    · -- K = 1
      have hK1' : K = 1 := by omega
      subst hK1'
      have hMeq : ∀ S, M S = Xd 0 S := by
        intro S; simp only [hM]; exact ciSup_unique
      have : ∫ S, M S ∂μ = 0 := by
        simp_rw [hMeq]
        simp only [hXd]
        rw [integral_sub (integrable_const _) (hEint 0), integral_const, hEmean 0]
        simp
      rw [this]; exact Real.sqrt_nonneg _
