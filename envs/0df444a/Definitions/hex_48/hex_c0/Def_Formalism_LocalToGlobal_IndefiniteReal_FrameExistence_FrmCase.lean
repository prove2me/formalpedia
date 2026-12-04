-- Prove2me | Definitions.hex_48.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FrmCase
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FrmCase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:45:35.460187+00:00
-- url     : https://prove2.me/theorems/48c08d06-3750-5a74-ba2d-3d1fea6153b4
-- title:
--   Frm Case
-- statement:
--   Definitions and structural lemmas for Frm Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FrmCase.lean

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
namespace Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev
variable {D : D7}
end Formalism.IndefR.Seed.Frm
end


