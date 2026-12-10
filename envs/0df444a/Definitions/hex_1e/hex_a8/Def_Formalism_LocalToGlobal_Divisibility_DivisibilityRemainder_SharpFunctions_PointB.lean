-- Prove2me | Definitions.hex_1e.hex_a8.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_PointB
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_PointB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:18:14.357031+00:00
-- url     : https://prove2.me/theorems/1ea8d744-3f52-57ac-b9d8-24506b524ad5
-- title:
--   Point B
-- statement:
--   Definitions and structural lemmas for Point B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/PointB.lean

import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Definitions.hex_3a.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_SharpFunctionalBoundFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
  Formalism.L2.RowDataTransport
namespace Formalism.L2.DIV.FunSharpTop
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
end Formalism.L2.DIV.FunSharpTop
end


