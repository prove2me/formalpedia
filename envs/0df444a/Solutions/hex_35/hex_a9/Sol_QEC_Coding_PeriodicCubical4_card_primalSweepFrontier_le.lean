-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.card_primalSweepFrontier_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T04:53:04.285704+00:00
-- url     : https://prove2.me/submissions/acb4357b-4eee-4cc3-905e-6639ba598a17

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_da.hex_8d.Def_QEC_Coding_Stabilizer_TwoDimensional_StripLogicalPath
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
import Theorems.hex_d3.hex_09.Thm_QEC_Coding_PeriodicCubical4_card_sweepSiteFrontier_le
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
variable {L : Nat} [NeZero L] [Fact (1 < L)]
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution (z w : ZMod L) (n : Nat) :
    (primalSweepFrontier z w n).card ≤ 4 * L := by
  exact Finset.card_image_le.trans (card_sweepSiteFrontier_le L n)
end QEC.Coding.PeriodicCubical4
