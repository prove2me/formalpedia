-- Prove2me | solution 1 for Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.norm_lt_one_iff_toZMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:47:20.196023+00:00
-- url     : https://prove2.me/submissions/bb2b8811-f800-49ac-a5c0-b4b55dedf893

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
theorem _root_.solution (x : ℤ_[l]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by

  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
