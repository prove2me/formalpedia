-- Prove2me | Definitions.hex_1c.hex_8d.Def_Formalism_LocalToGlobal_InpAtOf
-- name    : Formalism_LocalToGlobal_InpAtOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T08:31:02.028829+00:00
-- url     : https://prove2.me/theorems/1c8d2dae-f099-545a-8620-2845cf5d10e5
-- title:
--   Inp At Of
-- statement:
--   Definitions and structural lemmas for Inp At Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InpAtOf.lean

import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Definitions.hex_90.hex_70.Def_Formalism_LocalToGlobal_Divisibility_SumLeEtaSumNum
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
namespace Formalism.L2.RowDataTransport
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
end Formalism.L2.RowDataTransport
end


