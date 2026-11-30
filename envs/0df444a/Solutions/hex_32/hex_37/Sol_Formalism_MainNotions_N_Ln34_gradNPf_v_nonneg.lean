-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_v_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:01:33.361927+00:00
-- url     : https://prove2.me/submissions/19b99c66-8442-457d-a88b-33669221dbb7

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (a : O) : 0 ≤ v (ι a) := (hR (ι a)).2 ⟨a, rfl⟩
end Formalism.MainNotions.N.Ln34
