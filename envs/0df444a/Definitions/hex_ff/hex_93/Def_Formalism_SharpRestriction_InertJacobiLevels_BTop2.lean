-- Prove2me | Definitions.hex_ff.hex_93.Def_Formalism_SharpRestriction_InertJacobiLevels_BTop2
-- name    : Formalism_SharpRestriction_InertJacobiLevels_BTop2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:48:54.640414+00:00
-- url     : https://prove2.me/theorems/ff93b0a5-9f09-5ef4-ad6f-8593b34d411d
-- title:
--   BTop2
-- statement:
--   Definitions and structural lemmas for BTop2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/BTop2.lean

import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmRec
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
def bTop2 (sc : Scale) (C : FC) (R : Ranks) : ℝ :=
  sc.b' + 2 * (R.n : ℝ) * sc.delta1 * sc.x ^ sc.eps * G.La C.GK sc * sc.b' / (R.k : ℝ)
end Formalism.MainNotions.Inhab
end


