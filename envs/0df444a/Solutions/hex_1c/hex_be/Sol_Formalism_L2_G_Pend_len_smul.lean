-- Prove2me | solution 1 for Formalism.L2.G.Pend.len_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:36:51.885455+00:00
-- url     : https://prove2.me/submissions/40d3d7dd-5d11-49fc-a4a3-af03803ca2bd

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_90.hex_f2.Thm_Formalism_L2_G_Pend_lenLat_map
import Theorems.hex_c6.hex_9e.Thm_Formalism_L2_G_Pend_gamAt_ord
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) (L : (X.Pj j).Tup) (hL : (X.Pj j).IsLatTup L)
    (v : X.Pl) :
    len X v j ((X.Lv.lev j c).smul γ L) = len X v j L -
      ordP (X.G.P.W v) p (gamAt X j c γ v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det := by
  rw [gamAt_ord]
  have hS := (X.Pj j).setting (X.vJ j v)
  have := hS.frac_alt
  exact lenLat_map hS.p_unif _ (hL _)
end Formalism.L2.G.Pend
