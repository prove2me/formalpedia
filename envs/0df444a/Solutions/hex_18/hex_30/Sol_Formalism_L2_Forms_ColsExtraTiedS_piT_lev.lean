-- Prove2me | solution 1 for Formalism.L2.Forms.ColsExtraTiedS.piT_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:20:41.922321+00:00
-- url     : https://prove2.me/submissions/a646cd1d-0b1e-400c-b241-a9ae4960886b

import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Theorems.hex_67.hex_6b.Thm_Formalism_L2_Forms_ColsExtraTiedS_lev_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Forms
namespace Formalism.L2.Forms
namespace ColsExtraTiedS
theorem _root_.solution {D : D7} {C : ColsTiedSym D} {Fu : ColsFullS C} {L : SizeData₂ D} {hT : GatTies D}
    {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC}
    {ex : Extra D L hT Gi Gl K Y cX} (h : ColsExtraTiedS Fu ex) : PiTLevel D ex.lev ex.errX := by
  letI := D.host.cmStar
  rw [h.join.lev_eq, h.join.errX_eq]
  intro u v z hz y
  exact (Fu.1.levelZeroCompatibility u).fM_pi _ _ z hz y
end ColsExtraTiedS
end Formalism.L2.Forms
