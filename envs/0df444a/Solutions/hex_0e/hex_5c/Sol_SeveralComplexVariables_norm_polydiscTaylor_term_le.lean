-- Prove2me | solution 1 for SeveralComplexVariables.norm_polydiscTaylor_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:23.707224+00:00
-- url     : https://prove2.me/submissions/114ae016-8179-46c8-b9f7-e35884912c08

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_6c.hex_22.Thm_SeveralComplexVariables_norm_polydiscCauchyCoeffWithRadii_le
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.count_multiIndexList
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ s i) (m : Fin d → ℕ) :
    ‖(∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m‖ ≤
      M * ∏ i, (s i / R i) ^ m i := by
  calc
    _ ≤ (∏ i, ‖h i‖ ^ m i) * (M * ∏ i, (R i)⁻¹ ^ m i) := by
      rw [norm_smul, norm_prod]
      simp only [norm_pow]
      exact mul_le_mul_of_nonneg_left (norm_polydiscCauchyCoeffWithRadii_le hR hM m)
        (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
    _ = M * ∏ i, (‖h i‖ / R i) ^ m i := by
      simp only [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM0
      apply Finset.prod_le_prod
      · intro i hi
        exact pow_nonneg (div_nonneg (norm_nonneg _) (hR i).le) _
      · intro i hi
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hR i).le)
          (div_le_div_of_nonneg_right (hh i) (hR i).le) _
end SeveralComplexVariables
