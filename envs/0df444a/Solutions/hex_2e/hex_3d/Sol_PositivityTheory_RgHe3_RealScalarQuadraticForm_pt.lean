-- Prove2me | solution 1 for PositivityTheory.RgHe3.RealScalarQuadraticForm.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:17.651234+00:00
-- url     : https://prove2.me/submissions/7ba7ddac-5305-4f5e-8dae-8edf3631f779

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_79.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealScalarParts_PartsOfSquareIdentity
import Theorems.hex_f8.hex_d4.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_norm_smul_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.RealScalarQuadraticForm
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.RealScalarQuadraticForm
theorem _root_.solution {ν μ : Fin n → ℝ} {y : M} (hwt : IsWt E ν y) (a b : Fin n) :
    ‖E a b y - (if a = b then (μ a : ℂ) else 0) • y‖ ^ 2 =
      ‖E a b y‖ ^ 2 + if a = b then ((ν a - μ a) ^ 2 - ν a ^ 2) * ‖y‖ ^ 2 else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl, hwt a, ← sub_smul, ← Complex.ofReal_sub, norm_smul_sq, norm_smul_sq]
    ring
  · rw [if_neg h, if_neg h, zero_smul, sub_zero, add_zero]
end PositivityTheory.RgHe3.RealScalarQuadraticForm
