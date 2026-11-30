-- Prove2me | solution 1 for Formalism.MainNotions.S.LevR.Ctx.IsEePM.of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:40.167714+00:00
-- url     : https://prove2.me/submissions/844dfc1f-adb2-49dd-a9c9-618eb67a1d19

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}
namespace Formalism.MainNotions.S.LevR.Ctx
namespace IsEePM
theorem _root_.solution {n : ℕ} {M N : C.FM n} (h : IsEePM C SS b n M) (e : M = N) : IsEePM C SS b n N := e ▸ h
end IsEePM
end Formalism.MainNotions.S.LevR.Ctx
