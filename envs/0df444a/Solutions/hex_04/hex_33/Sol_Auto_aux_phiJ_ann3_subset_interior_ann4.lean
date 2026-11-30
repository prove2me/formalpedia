-- Prove2me | solution 1 for Auto.aux_phiJ_ann3_subset_interior_ann4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:46.825648+00:00
-- url     : https://prove2.me/submissions/c8bd9fec-36dc-4ee5-843c-bc73a8c19729

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) ⊆
      interior (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4)) := by
  let O : Set ℝ := {x | (1 / 16 : ℝ) < |x| ∧ |x| < 16}
  have hOopen : IsOpen O :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  have hsub : O ⊆ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 4) := by
    intro x hx
    change 1 / ((2 : ℝ) ^ (4 : ℕ)) ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ (4 : ℕ) * 1
    norm_num
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  intro x hx
  apply interior_maximal hsub hOopen
  change (1 : ℝ) / ((2 : ℝ) ^ 3) ≤ |x| ∧ |x| ≤ ((2 : ℝ) ^ 3) * 1 at hx
  norm_num at hx
  exact ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
end Auto
