-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.prin_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:50.258073+00:00
-- url     : https://prove2.me/submissions/29c6fbe5-6c69-42f7-829c-22cd9b75f8b4

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {n : ℕ} (mu : Fin n → ℤ) : DomLowerSet (prin mu) :=
  ⟨fun _ h => h.1, fun _ h _ hnu hle => ⟨hnu, fun a => (hle.1 a).trans (h.2.1 a), hle.2.trans h.2.2⟩⟩
end Formalism.MainNotions.LemmaBAlt
