-- Prove2me | Definitions.hex_b0.hex_b7.Def_Formalism_LocalToGlobal_Divisibility_RowsOfTiedSubspacesEq
-- name    : Formalism_LocalToGlobal_Divisibility_RowsOfTiedSubspacesEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:00:52.236152+00:00
-- url     : https://prove2.me/theorems/b0b79dc1-9065-530a-b8a2-dc3d2f2ec736
-- title:
--   Rows Of Tied Subspaces Eq
-- statement:
--   Definitions and structural lemmas for Rows Of Tied Subspaces Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RowsOfTiedSubspacesEq.lean

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed
import Theorems.hex_1f.hex_10.Thm_Formalism_L2_DIV_FamIn3_side_well_formed
import Theorems.hex_6a.hex_a5.Thm_P2M_Formalism_L2_Indef_Examples__four_wf0_f09ec81eba5b
import Theorems.hex_e0.hex_aa.Thm_P2M_Formalism_L2_Indef_Examples__four_wf1_910da18cdf10
import Theorems.hex_12.hex_4b.Thm_P2M_Formalism_L2_Indef_Examples__three_wf0_e39c78b3882a
import Theorems.hex_8d.hex_9e.Thm_P2M_Formalism_L2_Indef_Examples__three_wf1_0926f3d3ec2d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Rows Formalism.L2.Indef
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
def DivisionRowsFace.ofCompatibleData (T : TiedDataSK ex) (P : RowSideFamily ex) (h : RowSideDetermined T P) (hr : RowsHold0_3 P)
    (Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) : DivisionRowsFace L where
  Bs := P.A3.fam3.base3
  Am := P.A3.fam3.amb3
  fc := Formalism.IndefR.Cx.faceOf3 P.A3 P.P0 P.ψ0 P.Ps P.ψs (Classical.choose h.faces)
    (Classical.choose (Classical.choose_spec h.faces)) Zsc
  Zs := P.Zs
  stable := hr.zsSt
  inBlock := hr.zsBl
  wf0 := P.A3.side_well_formed (Classical.choose_spec hr.famOk) P.P0 P.ψ0 P.Zs hr.zsSt hr.zsBl hr.famSep
  wf1 := P.A3.side_well_formed (Classical.choose_spec hr.famOk) P.Ps P.ψs P.Zs hr.zsSt hr.zsBl hr.famSep
  what₂ := Classical.choose hr.rows0
end Formalism.L2.DIV
end


