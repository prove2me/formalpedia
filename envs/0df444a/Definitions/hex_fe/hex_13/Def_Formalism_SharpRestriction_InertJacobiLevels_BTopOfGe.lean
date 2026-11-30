-- Prove2me | Definitions.hex_fe.hex_13.Def_Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
-- name    : Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:26:44.56061+00:00
-- url     : https://prove2.me/theorems/fe130d45-cd41-51e1-b542-2fd9089f4ee7
-- title:
--   BTop Of Ge
-- statement:
--   Definitions and structural lemmas for BTop Of Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/BTopOfGe.lean

import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField
def mkSc (eps : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (x : ℝ) (hx : 1 < x) : Scale := ⟨x, eps, hx, h0, h1, 1, le_rfl⟩
end Formalism.MainNotions.Inhab
end


