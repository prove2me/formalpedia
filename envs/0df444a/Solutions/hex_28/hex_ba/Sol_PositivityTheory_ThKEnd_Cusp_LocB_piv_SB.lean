-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.piv_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:05.173807+00:00
-- url     : https://prove2.me/submissions/2b88bd54-380b-422a-b0fc-c69bbca135fb

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_76.hex_8c.Thm_PositivityTheory_ThKEnd_Cusp_LocB_box_SB
import Theorems.hex_4b.hex_4f.Thm_PositivityTheory_ThKEnd_Cusp_LocB_piv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution (h : IsUnif ϖ) (a : Fin n) (i : Fin d) (e : Fin n → Fin d → ℤ) :
    (Piv ϖ a i e).indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) ∈ SB (Matrix (Fin n) (Fin d) k) := by
  rw [piv_eq h a i e (fun x y => e x y + if x = a ∧ y = i then 1 else 0) fun _ _ => rfl]
  exact Submodule.sub_mem _ (box_SB _ _) (box_SB _ _)
end PositivityTheory.ThKEnd.Cusp.LocB
