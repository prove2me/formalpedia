-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:10:33.436379+00:00
-- url     : https://prove2.me/submissions/9169ee9a-ee1c-4a0e-90e4-fc2b2e141a38

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Theorems.hex_c9.hex_56.Thm_P2M_Formalism_L2_LocGap_Gal__Q_succ_93388ee0a86c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}
variable (l)
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (m k : ℕ) : ζQ l (m + k) ^ (l ^ k) = ζQ l m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ, pow_mul', ζQ_succ, ih]
end Formalism.L2.LocGap.Gal
