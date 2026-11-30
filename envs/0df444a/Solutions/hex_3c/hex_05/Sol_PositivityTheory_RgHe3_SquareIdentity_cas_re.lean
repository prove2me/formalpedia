-- Prove2me | solution 1 for PositivityTheory.RgHe3.SquareIdentity.cas_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:08.25673+00:00
-- url     : https://prove2.me/submissions/bfbfb37f-6680-40d0-a477-c80c8823a1e0

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
import Theorems.hex_a3.hex_e4.Thm_PositivityTheory_RgHe3_SquareIdentity_term
import Theorems.hex_4d.hex_59.Thm_PositivityTheory_RgHe3_SquareIdentity_inner_sum_re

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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.SquareIdentity
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.SquareIdentity
theorem _root_.solution (hU : IsInfUnitary ε E) (x : M) :
    (⟪casimir E x, x⟫_ℂ).re = ∑ a, ∑ b, (if ε a = ε b then (1 : ℝ) else -1) * ‖E b a x‖ ^ 2 := by
  unfold casimir
  have h := inner_sum_re (M := M) (fun a b => E a b * E b a) (fun _ => univ) x
  rw [h]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => term hU a b x
end PositivityTheory.RgHe3.SquareIdentity
