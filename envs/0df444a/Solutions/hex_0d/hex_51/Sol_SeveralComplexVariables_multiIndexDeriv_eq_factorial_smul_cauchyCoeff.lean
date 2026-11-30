-- Prove2me | solution 1 for SeveralComplexVariables.multiIndexDeriv_eq_factorial_smul_cauchyCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:49.322853+00:00
-- url     : https://prove2.me/submissions/c033c29e-ddc0-4bfb-aca7-e36725308b75

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_53.hex_6d.Thm_SeveralComplexVariables_cauchyTransform_zero_eq
public import Theorems.hex_ba.hex_53.Thm_SeveralComplexVariables_iteratedPartialDeriv_cauchyTransform_zero
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii
public import Theorems.hex_af.hex_46.Thm_SeveralComplexVariables_iteratedPartialDeriv_congrOn
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d → ℕ) :
    multiIndexDeriv m f c = (∏ i, (m i).factorial : ℂ) • polydiscCauchyCoeffWithRadii f c R m := by
  have hc : c ∈ polydiscWithRadii c R := mem_polydiscWithRadii.mpr (by simpa using hR)
  have hcongr := iteratedPartialDeriv_congrOn (isOpen_polydiscWithRadii c R)
    (fun z hz => (cauchyTransform_zero_eq hR hz hfc hfa).symm) (multiIndexList m) hc
  rw [multiIndexDeriv, hcongr, iteratedPartialDeriv_cauchyTransform_zero hR hfc hc]
  simp only [count_multiIndexList, polydiscCauchyCoeffWithRadii]
end SeveralComplexVariables
