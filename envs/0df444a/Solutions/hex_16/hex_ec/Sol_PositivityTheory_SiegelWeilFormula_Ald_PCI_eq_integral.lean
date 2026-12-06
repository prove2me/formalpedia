-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.PCI.eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:13.347459+00:00
-- url     : https://prove2.me/submissions/7465f837-d1a2-4a58-8c5a-c3f313d995c3

import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Definitions.hex_d6.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ContinuousAinApply
import Theorems.hex_7b.hex_11.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_eq
import Theorems.hex_f9.hex_01.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_one
import Theorems.hex_05.hex_6c.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_zero_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff LineDeriv
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']
theorem solution (f : SchwartzMap (κ' ⊕ κ'' → W) ℂ) (hf : ∀ x : κ' ⊕ κ'' → W, x ∘ Sum.inr = 0 → f x = 0)
    (x : κ' ⊕ κ'' → W) : f x = ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ f (Ain s x) (inr2 (x ∘ Sum.inr)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => f (Ain s x)) (fderiv ℝ f (Ain s x) (inr2 (x ∘ Sum.inr))) s := by
    intro s
    have hγ : HasDerivAt (fun s : ℝ => Ain 0 x + s • inr2 (x ∘ Sum.inr)) (inr2 (x ∘ Sum.inr)) s := by
      simpa using ((hasDerivAt_id s).smul_const (inr2 (x ∘ Sum.inr) : κ' ⊕ κ'' → W)).const_add (Ain 0 x)
    have hγ' : HasDerivAt (fun s : ℝ => Ain s x) (inr2 (x ∘ Sum.inr)) s := by
      rw [show (fun s : ℝ => Ain s x) = fun s : ℝ => Ain 0 x + s • inr2 (x ∘ Sum.inr) from funext fun s => Ain_eq s x]
      exact hγ
    exact (f.differentiableAt (x := Ain s x)).hasFDerivAt.comp_hasDerivAt_of_eq s hγ' rfl
  have hc : Continuous fun s : ℝ => fderiv ℝ f (Ain s x) (inr2 (x ∘ Sum.inr)) := by
    have h1 : Continuous fun s : ℝ => Ain s x := by
      rw [show (fun s : ℝ => Ain s x) = fun s : ℝ => Ain 0 x + s • inr2 (x ∘ Sum.inr) from funext fun s => Ain_eq s x]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact ((f.smooth ⊤).continuous_fderiv (by simp)).comp h1 |>.clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun s _ => hd s)
    (hc.intervalIntegrable _ _)
  rw [Ain_one, hf _ (Ain_zero_inr x), sub_zero, intervalIntegral.integral_of_le zero_le_one] at h
  exact h.symm
