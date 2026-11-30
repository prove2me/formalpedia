-- Prove2me | Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:37.232833+00:00
-- url     : https://prove2.me/theorems/db1be1fd-d779-4377-96f7-d4f4f84829d5
-- title:
--   Lam XEquivariant
-- statement:
--   Definitions and structural lemmas for Lam XEquivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Count.Test
open Formalism.MainNotions.S GlobalTheory.Count
variable (I : AutInst)
end GlobalTheory.Count.Test


