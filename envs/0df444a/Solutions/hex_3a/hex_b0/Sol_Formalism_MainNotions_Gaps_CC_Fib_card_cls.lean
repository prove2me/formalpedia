-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.card_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:14.240679+00:00
-- url     : https://prove2.me/submissions/5a8b8602-dd32-41db-9ac8-4efe5594702d

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_3a.hex_42.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_clsRep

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
theorem _root_.solution {Γ K U : Subgroup G} (hUK : U ≤ K) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ g : G, Finite (Gam Γ K g)) (htriv : ∀ x : G, Gam Γ U x = ⊥) :
    (Nat.card (DoubleCoset.Quotient (Γ : Set G) U) : ℝ) =
      ∑ c : DoubleCoset.Quotient (Γ : Set G) K,
        (Nat.card (K ⧸ U.subgroupOf K) : ℝ) / Nat.card (Gam Γ K (Quotient.out c)) := card_clsRep hUK Quotient.out (DoubleCoset.out_eq' Γ K) (fun c => hfin _) htriv
end Formalism.MainNotions.Gaps.CC.Fib
