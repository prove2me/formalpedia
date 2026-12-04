-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.fibCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:04.088022+00:00
-- url     : https://prove2.me/submissions/eca9d13b-2ba2-4aa3-b165-8cd8f0891ee4

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_1d.hex_b5.Thm_Formalism_MainNotions_Gaps_CC_Fib_Gam_eq_bot_iff
import Theorems.hex_64.hex_36.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_clsRep_mass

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
open Formalism.UG
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution : FibCount := by
  unfold Formalism.MainNotions.Gaps.CC.FibCount
  intro G _ Γ U K hUK hidx hfinK hstab htriv s hs
  classical
  haveI : Fintype (ClassSet Γ K) := Fintype.ofFinite _
  haveI : (U.subgroupOf K).FiniteIndex := ⟨hidx⟩
  have hfin : ∀ c, Finite (Gam Γ K (s c)) := fun c =>
    @Finite.of_equiv _ _ (hstab (s c)) (GamEquivSet Γ K (s c)).symm
  have htriv' : ∀ x : G, Gam Γ U x = ⊥ := fun x =>
    Gam_eq_bot_iff.2 fun γ hγ hU => Subtype.ext_iff.1 (htriv x ⟨γ, hγ⟩ hU)
  rw [card_clsRep_mass hUK s hs hfin htriv', finsum_eq_sum_of_fintype, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.card_congr (GamEquivSet Γ K (s c))]
  rfl
end Formalism.MainNotions.Gaps.CC.Fib
