-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.rowsAF_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:49.706264+00:00
-- url     : https://prove2.me/submissions/f37cc7ee-d708-44c8-89d2-92b9b5dfe300

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_dd.hex_18.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of_dataB_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : StandardLattice.RowsAF Fm :=
    fun C0 => ⟨(44 : ℝ) ^ 4, fun x h3 hx i Δ w hB => JDB.rowsA_of_dataB_fam Fm x h3 hx i C0 Δ w hB⟩
end Formalism.MainNotions.GlobalTheoryTheory
