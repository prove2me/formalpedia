-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.countF_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:27:10.961876+00:00
-- url     : https://prove2.me/submissions/7ac1ebce-1a73-40b9-97dd-a65920ea4b26

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_bc.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_countF_of
import Theorems.hex_f8.hex_5d.Thm_Formalism_MainNotions_GlobalTheoryTheory_logGam_le
import Theorems.hex_00.hex_42.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataB_fam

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.PartFiveFamilyBounds Fm) : Lnk.CountF Fm :=
  countF_of Fm (max 5 (Fm.CYL + 1)) h
    ⟨3, fun x h3 hx i => ⟨_, JDB.dataB_fam Fm x h3 hx i⟩⟩
    ⟨0, fun x _ hx i u => logGam_le Fm x hx i u⟩
end Formalism.MainNotions.GlobalTheoryTheory
