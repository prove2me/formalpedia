-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_error_hoeffding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:14.238139+00:00
-- url     : https://prove2.me/submissions/75845b25-dc93-41a1-b8d4-c77defef46e4

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.HSELAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

end FoundationsML.ModelSelection.HSELAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.HSELAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h₁ h₂ : X → Y) (hA₁ : MeasurableSet {x | h₁ x ≠ c x})
    (hA₂ : MeasurableSet {x | h₂ x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hlt : GeneralizationError D c h₁ < GeneralizationError D c h₂) :
    (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h₂ ≤ EmpiricalError S c h₁}).toReal ≤
      Real.exp (-(m * (GeneralizationError D c h₂ - GeneralizationError D c h₁) ^ 2 / 2)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A₁ := {x | h₁ x ≠ c x} with hA₁def
  set A₂ := {x | h₂ x ≠ c x} with hA₂def
  set R₁ := GeneralizationError D c h₁ with hR₁
  set R₂ := GeneralizationError D c h₂ with hR₂
  set Δ := R₂ - R₁ with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set W : X → ℝ := fun x => A₁.indicator (1 : X → ℝ) x - A₂.indicator (1 : X → ℝ) x with hW
  have hWm : Measurable W := (measurable_one.indicator hA₁).sub (measurable_one.indicator hA₂)
  have hWb : ∀ x, W x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x
    by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;> simp [hW, h1, h2]
  -- mean of W
  have hEW : ∫ x, W x ∂D = -Δ := by
    have int1 : Integrable (fun x => A₁.indicator (1 : X → ℝ) x) D :=
      (integrable_const (1 : ℝ)).indicator hA₁
    have int2 : Integrable (fun x => A₂.indicator (1 : X → ℝ) x) D :=
      (integrable_const (1 : ℝ)).indicator hA₂
    have i1 : ∫ x, A₁.indicator (1 : X → ℝ) x ∂D = R₁ := by
      rw [integral_indicator_one hA₁]; rfl
    have i2 : ∫ x, A₂.indicator (1 : X → ℝ) x ∂D = R₂ := by
      rw [integral_indicator_one hA₂]; rfl
    rw [hW]
    rw [integral_sub int1 int2, i1, i2, hΔ]
    ring
  have hEi : ∀ i : Fin m, μ[fun ω : Fin m → X => W (ω i)] = -Δ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin m => D) i
    have e := integral_map (μ := μ) (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable
      hWm.aestronglyMeasurable
    rw [hmp.map_eq] at e
    rw [← hEW]; exact e.symm
  -- sub-Gaussian centred coordinates
  set Z : Fin m → (Fin m → X) → ℝ := fun i ω => W (ω i) + Δ with hZ
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Z i) 1 μ := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ω : Fin m → X => W (ω i))
      (a := -1) (b := 1) (hWm.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall (fun ω => hWb (ω i)))
    rw [hEi i] at h
    have hc : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
      ext; simp; norm_num
    rw [hc] at h
    convert h using 2 with ω
    simp [hZ]
  have hind : iIndepFun Z μ := by
    have := iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => W x + Δ)
      (fun _ => (hWm.add_const Δ).aemeasurable)
    exact this
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (μ := μ) hind hsub (ε := m * Δ) (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast] at hH
  -- event inclusion
  have hincl : {S : Fin m → X | EmpiricalError S c h₂ ≤ EmpiricalError S c h₁} ⊆
      {ω | (m : ℝ) * Δ ≤ ∑ i : Fin m, Z i ω} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    rw [emp_eq_ind, emp_eq_ind, div_le_div_iff_of_pos_right hmr] at hS
    have : ∑ i : Fin m, Z i S =
        (∑ i : Fin m, A₁.indicator (1 : X → ℝ) (S i)) -
          (∑ i : Fin m, A₂.indicator (1 : X → ℝ) (S i)) + m * Δ := by
      simp only [hZ, hW, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]; linarith
  have hmono : μ.real {S : Fin m → X | EmpiricalError S c h₂ ≤ EmpiricalError S c h₁} ≤
      μ.real {ω | (m : ℝ) * Δ ≤ ∑ i : Fin m, Z i ω} :=
    measureReal_mono hincl (measure_ne_top _ _)
  have hfin : -((m : ℝ) * Δ) ^ 2 / (2 * m) = -(m * Δ ^ 2 / 2) := by
    field_simp
  rw [hfin] at hH
  exact hmono.trans hH
