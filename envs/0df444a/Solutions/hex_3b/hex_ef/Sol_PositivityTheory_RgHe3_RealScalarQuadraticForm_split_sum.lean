-- Prove2me | solution 1 for PositivityTheory.RgHe3.RealScalarQuadraticForm.split_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:35.204048+00:00
-- url     : https://prove2.me/submissions/5ae5109d-bbd3-4636-9897-d6f4477a2db2

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_79.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealScalarParts_PartsOfSquareIdentity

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
theorem _root_.solution (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, f a b = ∑ a, ∑ b ∈ univ.filter (fun b => ε b = ε a), f a b +
      ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), f a b := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => (sum_filter_add_sum_filter_not univ (fun b => ε b = ε a) (f a)).symm
end PositivityTheory.RgHe3.RealScalarQuadraticForm
