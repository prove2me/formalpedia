-- Prove2me | Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
-- name    : Formalism_SharpRestriction_DFam
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:59:54.226451+00:00
-- url     : https://prove2.me/theorems/8c4638d3-1436-4622-b68e-ddbf7b4e5e3c
-- title:
--   DFam
-- statement:
--   Definitions and structural lemmas for DFam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DFam.lean

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions
def DFam : Type 1 := ∀ ε : ℝ, 0 < ε → ε < 1 / 52 → Fam ε
end Formalism.MainNotions
end


