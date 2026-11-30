-- Prove2me | solution 1 for TDudley.integrable_step_sup_of_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:31.136291+00:00
-- url     : https://prove2.me/submissions/2975d391-0577-4cc3-ac0c-4c950f7dc636

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable
import Theorems.hex_4f.hex_6e.Thm_integrable_ciSup_abs_of_fintype


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {V : Set α} (hV_fin : V.Finite) (hV_subset : V ⊆ T)
  (f : α → α) (hf : ∀ z ∈ V, f z ∈ T) :
  Integrable (fun ω => ⨆ z ∈ V, |X ω z - X ω (f z)|) P := by
    cases' hV_fin.exists_finset_coe with F hF
    by_cases hF_nonempty : F.Nonempty
    · set Y : F → Ω → ℝ := fun z ω => X ω z - X ω (f z)
      have hY_int : ∀ z : F, Integrable (Y z) P := by
        intro z
        exact (h_sg z.val (hV_subset (hF.subset z.prop)) (f z.val)
          (hf z.val (hF.subset z.prop))).integrable
      haveI : Nonempty F := ⟨⟨hF_nonempty.choose, hF_nonempty.choose_spec⟩⟩
      have h_int := integrable_ciSup_abs_of_fintype (Y := Y) hY_int
      convert h_int using 1
      rw [← hF]
      congr 1 with ω
      have hbdd : BddAbove
          (Set.range fun z : (↑F : Set α) => |X ω z - X ω (f z)|) := by
        exact Finite.bddAbove_range _
      have hbot : sSup (∅ : Set ℝ) ≤
          (⨆ z : (↑F : Set α), |X ω z - X ω (f z)|) := by
        refine le_trans ?_ (le_ciSup hbdd ⟨hF_nonempty.choose, hF_nonempty.choose_spec⟩)
        simp
      rw [← ciSup_subtype_fun hbdd hbot]
      rfl
    · rw [← hF]
      rw [Finset.not_nonempty_iff_eq_empty.mp hF_nonempty]
      simp
end TDudley
