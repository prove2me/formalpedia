-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.lamAt_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:36:06.182157+00:00
-- url     : https://prove2.me/submissions/72f29072-bb24-461b-9088-4420cbb26d36

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_85.hex_81.Thm_Formalism_L2_G_RelativeIndexFlags_Core_lamStar_anti
import Theorems.hex_48.hex_e3.Thm_Formalism_L2_G_RelativeIndexFlags_Core_lamAt_odd
import Theorems.hex_64.hex_29.Thm_Formalism_L2_G_RelativeIndexFlags_Core_lamAt_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant lam0) (s : Fin n') :
    Antitone (lamAt lam0 s) := by
  by_cases hs : Even s.val
  · rw [lamAt_even lam0 s hs]; exact hd s
  · rw [lamAt_odd lam0 s hs]; exact lamStar_anti _ (hd s)
end Formalism.L2.G.RelativeIndexFlags.Core
