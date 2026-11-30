-- Prove2me | solution 1 for GlobalTheory.SemisimpleDecomp.isInv_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:06:06.976363+00:00
-- url     : https://prove2.me/submissions/9a49ee58-ddc8-4a04-8ae0-969dbde028e4

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SemisimpleDecomp
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}
namespace GlobalTheory.SemisimpleDecomp
theorem _root_.solution (ρ : Γ →* GL (Fin a) k) : IsInv ρ ⊤ := fun _ _ _ => Submodule.mem_top
end GlobalTheory.SemisimpleDecomp
