-- Prove2me | Definitions.hex_06.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke
-- name    : Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:47:09.596975+00:00
-- url     : https://prove2.me/theorems/06f60773-3d99-5769-97a2-12efc59ee2ca
-- title:
--   Inputs Hecke
-- statement:
--   Definitions and structural lemmas for Inputs Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/HeckeNonvanishing/InputsHecke.lean

import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Theta
namespace Formalism.IndefR.ThmB.InputsHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.IndefR.ThmB.InputsHecke
end


