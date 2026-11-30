-- Prove2me | solution 1 for SeveralComplexVariables.torusIntegrable_cauchyKernel_multi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:52.376052+00:00
-- url     : https://prove2.me/submissions/1ad72172-f3d5-4759-bd5e-79e5c559bcbc

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_19.hex_9f.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torusWithRadii
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_b8.hex_64.Thm_SeveralComplexVariables_continuous_torusMapWithRadii
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii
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
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hw : w ∈ polydiscWithRadii c R)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R)) (m : Fin d → ℕ) :
    TorusIntegrable (fun z => cauchyKernel m w z • f z) c R := by
  have hfθ : ContinuousOn (fun θ => f (torusMap c R θ))
      (Icc (0 : Fin d → ℝ) (fun _ => 2 * π)) :=
    hfc.comp (continuous_torusMapWithRadii c R).continuousOn
      (fun θ _ => torusMap_mem_closedPolydiscWithRadii (fun i => (hR i).le) θ)
  have hk : ContinuousOn (fun θ => cauchyKernel m w (torusMap c R θ))
      (Icc (0 : Fin d → ℝ) (fun _ => 2 * π)) := by
    apply continuousOn_finsetProd
    intro i hi
    apply ContinuousOn.pow
    refine (((continuous_apply i).comp (continuous_torusMapWithRadii c R)).continuousOn.sub
      continuousOn_const).inv₀ (fun θ hθ => ?_)
    exact sub_ne_zero.mpr (cauchyKernel_ne_zero_on_torusWithRadii hR
      (by simpa [dist_eq_norm] using mem_polydiscWithRadii.mp hw i))
  exact (hk.smul hfθ).integrableOn_compact isCompact_Icc
end SeveralComplexVariables
