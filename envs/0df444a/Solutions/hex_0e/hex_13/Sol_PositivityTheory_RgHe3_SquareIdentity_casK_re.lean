-- Prove2me | solution 1 for PositivityTheory.RgHe3.SquareIdentity.casK_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:15.005183+00:00
-- url     : https://prove2.me/submissions/449724ba-b313-4dd4-b5d4-e906538252f2

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
import Theorems.hex_a3.hex_e4.Thm_PositivityTheory_RgHe3_SquareIdentity_term
import Theorems.hex_4d.hex_59.Thm_PositivityTheory_RgHe3_SquareIdentity_inner_sum_re
import Theorems.hex_88.hex_8b.Thm_PositivityTheory_RgHe3_SquareIdentity_swap_eq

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
    (⟪casimirK ε E x, x⟫_ℂ).re = ∑ a, ∑ b ∈ univ.filter (fun b => ε b = ε a), ‖E a b x‖ ^ 2 := by
  calc (⟪casimirK ε E x, x⟫_ℂ).re
      = ∑ a, ∑ b ∈ univ.filter (fun b => ε b = ε a), ‖E b a x‖ ^ 2 := by
        unfold casimirK
        have h := inner_sum_re (fun a b => E a b * E b a) (fun a => univ.filter (fun b => ε b = ε a)) x
        rw [h]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
        rw [term hU, if_pos (mem_filter.mp hb).2.symm, one_mul]
    _ = _ := swap_eq (fun a b => ‖E a b x‖ ^ 2)
end PositivityTheory.RgHe3.SquareIdentity
