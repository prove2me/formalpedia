-- Prove2me | solution 1 for SeveralComplexVariables.norm_sub_le_sum_of_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:18.044386+00:00
-- url     : https://prove2.me/submissions/d5e2e529-21ee-448d-a83f-59a7ccac6447

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {s : ι → Set ℂ} {f : (ι → ℂ) → F} {C : ℝ}
    (hf : ∀ z ∈ Set.pi univ s, ∀ i, ∀ w ∈ s i,
      ‖f (update z i w) - f z‖ ≤ C * ‖w - z i‖)
    {x y : ι → ℂ} (hx : x ∈ Set.pi univ s) (hy : y ∈ Set.pi univ s) :
    ‖f y - f x‖ ≤ ∑ i, C * ‖y i - x i‖ := by
  have hmem (t : Finset ι) : (fun i => if i ∈ t then y i else x i) ∈ Set.pi univ s := by
    intro i hi
    dsimp only
    split_ifs <;> [exact hy i hi; exact hx i hi]
  have hstep (t : Finset ι) :
      ‖f (fun i => if i ∈ t then y i else x i) - f x‖ ≤ ∑ i ∈ t, C * ‖y i - x i‖ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have heq : (fun j => if j ∈ insert i t then y j else x j) =
          update (fun j => if j ∈ t then y j else x j) i (y i) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [heq, Finset.sum_insert hi]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (fun j => if j ∈ t then y j else x j)) _).trans
        (add_le_add ?_ ih)
      simpa [hi] using hf _ (hmem t) i (y i) (hy i (mem_univ i))
  simpa using hstep Finset.univ
end SeveralComplexVariables
