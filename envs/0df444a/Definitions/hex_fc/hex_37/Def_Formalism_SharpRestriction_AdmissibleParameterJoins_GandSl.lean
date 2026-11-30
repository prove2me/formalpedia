-- Prove2me | Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:40.824425+00:00
-- url     : https://prove2.me/theorems/fc3723da-5fec-5a70-bd0f-e5e579895d17
-- title:
--   Gand Sl
-- statement:
--   Definitions and structural lemmas for Gand Sl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
def ExcSplit (L : SizeData₂ D) : Prop :=
  ∀ u p, p.Prime → Formalism.MainNotions.LocalQuadraticParts.Exc L u p → p = D.host.d ∨ ¬ InertK D p
end Formalism.MainNotions.J
end


