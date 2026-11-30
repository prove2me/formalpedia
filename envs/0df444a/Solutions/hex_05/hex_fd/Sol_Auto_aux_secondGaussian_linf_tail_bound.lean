-- Prove2me | solution 1 for Auto.aux_secondGaussian_linf_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:10:48.333964+00:00
-- url     : https://prove2.me/submissions/2600611b-a013-4875-ac41-ef24a49fe65b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d2.hex_f6.Thm_Auto_aux_secondGaussian_tail_closed_le_four

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {g : ℝ → ℂ} (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ x : ℝ,
      ‖g x‖ ≤ A * (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0)) :
    sSup (Set.range fun x : ℝ => ‖g x‖) ≤ 4 * A := by
  apply csSup_le
  · exact ⟨‖g 0‖, ⟨0, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  calc
    ‖g x‖ ≤ A * (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) := hpoint x
    _ ≤ A * 4 := mul_le_mul_of_nonneg_left (aux_secondGaussian_tail_closed_le_four x) hA
    _ = 4 * A := by ring
end Auto
