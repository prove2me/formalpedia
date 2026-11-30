-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.isUnitri_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:03:09.146244+00:00
-- url     : https://prove2.me/submissions/a20d3a3e-4864-42b5-9908-91620b845e1c

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Theorems.hex_75.hex_f1.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_one
import Theorems.hex_17.hex_c4.Thm_Formalism_MainNotions_Gaps_MI_isUnitri_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {A : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) (d : ℕ) :
    IsUnitri (A ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact isUnitri_one
  | succ d ih => rw [pow_succ]; exact isUnitri_mul ih hA
end Formalism.MainNotions.Gaps.MI
