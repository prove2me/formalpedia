-- Prove2me | solution 1 for LateralTheory.KummerTheory.IndPf.iSup_fin_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:01.869155+00:00
-- url     : https://prove2.me/submissions/569ca436-baf8-4e88-9171-e6b2dbe33b93

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.IndPf
theorem _root_.solution {Y : Scheme.{0}} {n : ℕ} (V : Fin (n + 1) → Y.Opens) :
    (⨆ i, V i) = (⨆ i : Fin n, V i.castSucc) ⊔ V (Fin.last n) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup (fun j : Fin n => V j.castSucc) j)
  · exact sup_le (iSup_le fun j => le_iSup V j.castSucc) (le_iSup V _)
end LateralTheory.KummerTheory.IndPf
