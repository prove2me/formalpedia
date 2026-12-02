-- Prove2me | solution 1 for UnitaryProducts.Prose.contDiffOn_two_of_integral_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:41.801138+00:00
-- url     : https://prove2.me/submissions/da4a9c02-a034-4519-abf8-3122d145ef49

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_7e.hex_fc.Thm_UnitaryProducts_Prose_hasDerivWithinAt_Icc_of_continuous_derivative
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
namespace UnitaryProducts.Prose
theorem _root_.solution {F G H : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hH : ContinuousOn H (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s)
    (hdd : ∀ s ∈ Ioo a b, HasDerivAt G (H s) s) :
    ContDiffOn ℝ 2 F (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt F (G s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt G (H s) (Icc a b) s) := by
  have hdw := fun (s : ℝ) (hs : s ∈ Icc a b) ↦
    hasDerivWithinAt_Icc_of_continuous_derivative hab hF hG hd hs
  have hddw := fun (s : ℝ) (hs : s ∈ Icc a b) ↦
    hasDerivWithinAt_Icc_of_continuous_derivative hab hG hH hdd hs
  have huniq := uniqueDiffOn_Icc hab
  have he : EqOn (derivWithin F (Icc a b)) G (Icc a b) :=
    fun s hs ↦ (hdw s hs).derivWithin (huniq s hs)
  have he' : EqOn (derivWithin G (Icc a b)) H (Icc a b) :=
    fun s hs ↦ (hddw s hs).derivWithin (huniq s hs)
  have hcG : ContDiffOn ℝ 1 G (Icc a b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_derivWithin huniq]
    exact ⟨fun s hs ↦ (hddw s hs).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hH.congr (fun s hs ↦ he' hs))⟩
  refine ⟨?_, hdw, hddw⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_derivWithin huniq]
  exact ⟨fun s hs ↦ (hdw s hs).differentiableWithinAt, by simp,
    hcG.congr (fun s hs ↦ he hs)⟩
end UnitaryProducts.Prose
