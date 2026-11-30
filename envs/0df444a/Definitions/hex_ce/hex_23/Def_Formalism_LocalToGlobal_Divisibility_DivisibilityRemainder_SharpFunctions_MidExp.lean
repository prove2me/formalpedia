-- Prove2me | Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:11.085977+00:00
-- url     : https://prove2.me/theorems/ce23317f-be06-5c6b-93b2-efa70956049e
-- title:
--   Mid Exp
-- statement:
--   Definitions and structural lemmas for Mid Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV.FunSharpTop
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
def reExp (f : List ℝ → ℝ) (l : List ℝ) : List ℝ := l.take 16 ++ f (l.take 16) :: l.drop 17
def sharpThresholdTransform (K : TransportedAlt) : TransportedAlt := ⟨K.pre, K.t, K.mid, fun l => K.last (reExp K.mid l)⟩
end Formalism.L2.DIV.FunSharpTop
end


