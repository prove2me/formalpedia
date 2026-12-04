-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.card_clsRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:45:37.77395+00:00
-- url     : https://prove2.me/submissions/e9282f78-1f4b-4ad3-bf23-d9e1988f2fc8

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_da.hex_50.Thm_Formalism_MainNotions_Gaps_CC_Fib_stabilizer_eq_bot
import Theorems.hex_5c.hex_ec.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_orbits_of_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution {Γ K U : Subgroup G} (hUK : U ≤ K) (rep : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hrep : ∀ c, DoubleCoset.mk Γ K (rep c) = c) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ c, Finite (Gam Γ K (rep c))) (htriv : ∀ x : G, Gam Γ U x = ⊥) :
    (Nat.card (DoubleCoset.Quotient (Γ : Set G) U) : ℝ) =
      ∑ c, (Nat.card (K ⧸ U.subgroupOf K) : ℝ) / Nat.card (Gam Γ K (rep c)) := by
  rw [Nat.card_congr (fibRep hUK rep hrep), Nat.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  haveI := hfin c
  exact card_orbits_of_free _ _ (stabilizer_eq_bot hUK (rep c) (fun k => htriv _))
end Formalism.MainNotions.Gaps.CC.Fib
