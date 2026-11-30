-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.log_height_family_of_part_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:51.369717+00:00
-- url     : https://prove2.me/submissions/2b045c62-eba6-416b-b496-5c6e9c4da25d

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_46.hex_24.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_height_family_of_gap_data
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
namespace _root_.Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.PartFiveFamilyBounds Fm) : ShortIntervalPrimes.proportionalityInputFamily Fm :=
  ShortIntervalPrimes.log_height_family_of_gap_data Fm (max 5 (Fm.CYL + 1)) h ⟨3, fun x h3 hx i => ⟨_, _, JDB.dataB_fam Fm x h3 hx i⟩⟩
end _root_.Formalism.MainNotions.ShortIntervalPrimes
end Formalism.MainNotions.GlobalTheoryTheory
