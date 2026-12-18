-- Prove2me | Definitions.hex_5f.hex_1d.Def_Formalism_LocalToGlobal_Wire4F
-- name    : Formalism_LocalToGlobal_Wire4F
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:07.966005+00:00
-- url     : https://prove2.me/theorems/5f1d0b5e-6ed2-5786-87fd-9f3c764fce82
-- title:
--   Wire4 F
-- statement:
--   Definitions and structural lemmas for Wire4 F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Wire4F.lean

import Definitions.hex_fb.hex_fb.Def_Formalism_LocalToGlobal_FiniteTOf
import Definitions.hex_1c.hex_8d.Def_Formalism_LocalToGlobal_InpAtOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx Formalism.L2.Top3 Formalism.L2.Top4 Formalism.L2.RowDataTransport Formalism.L2.DIV.Arith4S
namespace Formalism.L2.Top4Wire2
variable {𝒜 : FamClass} {sel : Formalism.L2.TSel 𝒜} {selS : SelS 𝒜 sel} {selP : BaseLevelCompatibleSelection 𝒜 sel} {selDH : SelDH 𝒜 sel}
  {selC : ColumnCompatibleSelection 𝒜 sel selP} {selK : SelK 𝒜 sel}
end Formalism.L2.Top4Wire2
end


