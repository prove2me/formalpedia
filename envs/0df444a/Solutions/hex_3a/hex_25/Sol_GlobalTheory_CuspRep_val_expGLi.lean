-- Prove2me | solution 1 for GlobalTheory.CuspRep.val_expGLi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:30.660209+00:00
-- url     : https://prove2.me/submissions/8730492d-5a77-4972-9f09-95bc65453592

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CuspRep
theorem _root_.solution (a : ℕ) (X : Matrix (Fin a) (Fin a) (Cinf E)) :
    (expGLi a X).val = NormedSpace.exp X := rfl
end GlobalTheory.CuspRep
