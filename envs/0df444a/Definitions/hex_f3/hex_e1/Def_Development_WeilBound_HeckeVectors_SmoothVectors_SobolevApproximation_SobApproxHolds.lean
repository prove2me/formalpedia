-- Prove2me | Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
-- name    : Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:30:27.453998+00:00
-- url     : https://prove2.me/theorems/f3e1af6f-42e6-5bf4-a166-c1455a7ccf8f
-- title:
--   Sob Approx Holds
-- statement:
--   Definitions and structural lemmas for Sob Approx Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/SobApproxHolds.lean

import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
import Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.D.gk.HC
open Formalism.IndefR.Tow.SobPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end CompanionTheory.D.gk.HC


