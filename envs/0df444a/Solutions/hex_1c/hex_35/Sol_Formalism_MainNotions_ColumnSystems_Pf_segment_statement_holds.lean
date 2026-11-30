-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segment_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:59:24.037072+00:00
-- url     : https://prove2.me/submissions/637e70e4-a54c-4868-8973-6ed75dc74be0

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_6f.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_ne_start

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CE1 CE2 : ℝ) : PointsLemma D C0 CE1 CE2 := by
  intro X _ O _ _ _ j aT' m hne haT
  have h1 : segATop X.TT aT' j = segATop X.TT X.aT j :=
    funext fun i => haT _ (pos_ne_start _ _ _)
  have h2 : segAPlus X.TT aT' j = segAPlus X.TT X.aT j := haT _ hne
  rw [h1, h2]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
