-- Prove2me | Definitions.hex_79.hex_ba.Def_Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
-- name    : Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:38:55.426509+00:00
-- url     : https://prove2.me/theorems/79baa878-8779-5e74-9a49-bb4e690c7bc3
-- title:
--   Gauge Form Bound Of Uniform Size
-- statement:
--   Definitions and structural lemmas for Gauge Form Bound Of Uniform Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean

import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV.HookProducts.Row4C
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
def EcHH (l : List ℝ) : ℝ := 9 * (max (l.headD 0) 5 + 3) + 2
end Formalism.MainNotions.DIV.HookProducts.Row4C
end


