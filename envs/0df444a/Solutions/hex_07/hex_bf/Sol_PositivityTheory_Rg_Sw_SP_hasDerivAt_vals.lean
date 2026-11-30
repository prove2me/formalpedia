-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.hasDerivAt_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:39.557259+00:00
-- url     : https://prove2.me/submissions/8fe87615-e0cd-4578-b47e-2eab89a2e17e

import Mathlib
import Definitions.hex_9a.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeB
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Theorems.hex_c4.hex_85.Thm_PositivityTheory_Rg_Sw_SP_hYm
import Theorems.hex_d7.hex_bb.Thm_PositivityTheory_Rg_Sw_SP_hYp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution (s : ℂ) (x : MC n) (hx : x ∈ OmS s) (k l : Fin n) (kk : Bool × Fin n × Fin n) :
    HasDerivAt (fun t : ℂ => vals s (x + t • eU k l) kk) (gD s x k l kk) 0 := by
  obtain ⟨b, a, d⟩ := kk
  cases b
  · simpa [vals, gD] using hYm n s x (eU k l) hx.1 a d
  · simpa [vals, gD] using hYp n s x (eU k l) hx.2.1 a d
end PositivityTheory.Rg.Sw.SP
