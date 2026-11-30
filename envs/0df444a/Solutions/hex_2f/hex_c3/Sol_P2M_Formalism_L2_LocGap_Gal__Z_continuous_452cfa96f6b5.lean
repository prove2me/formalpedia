-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Z_continuous_452cfa96f6b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:20.376093+00:00
-- url     : https://prove2.me/submissions/aa9a5a92-755f-4bb5-a063-cba693605700

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal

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
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution : Continuous (χZ l) := by
  first
    | exact cyclotomicCharacter.continuous l ℚ_[l] (Om l)
    | (unfold χZ; exact cyclotomicCharacter.continuous l ℚ_[l] (Om l))
end Formalism.L2.LocGap.Gal
