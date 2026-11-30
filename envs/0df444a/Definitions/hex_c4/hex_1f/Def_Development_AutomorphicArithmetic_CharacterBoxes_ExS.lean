-- Prove2me | Definitions.hex_c4.hex_1f.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExS
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_ExS
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:12.764195+00:00
-- url     : https://prove2.me/theorems/c41fbc4c-5656-414b-9819-f147accc92b2
-- title:
--   Ex S
-- statement:
--   Definitions and structural lemmas for Ex S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ExS.lean

import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
def ExS (𝒜 : FamClass) (cT : ℝ → ℝ → ℝ) : Prop :=
  ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req →
    Formalism.MainNotions.DesignChoices (Formalism.MainNotions.WithTw fun Fm => 𝒜 Fm ∧ G.cls la Fm) 3 cT
end UpperTheory.Top
end


