-- Prove2me | solution 1 for PositivityTheory.KB.bStarOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:59.322646+00:00
-- url     : https://prove2.me/submissions/37150093-2c1d-4905-90fc-41ce62cdc0f8

import Definitions.hex_72.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SInv
import Definitions.hex_b3.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SurjectivityCase_SSurjOf
import Definitions.hex_45.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_SWtOddOf
import Definitions.hex_90.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddSpanRank_SBStarOddOf
import Definitions.hex_df.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_FinalOdd
import Theorems.hex_49.hex_6e.Thm_P2M_PositivityTheory_KB_sSep__e13f2fd20a84
import Theorems.hex_90.hex_af.Thm_PositivityTheory_KB_sBStarOdd_of
import Theorems.hex_5c.hex_33.Thm_PositivityTheory_KB_sBridge
import Theorems.hex_35.hex_b1.Thm_PositivityTheory_KB_sCen
import Theorems.hex_18.hex_26.Thm_PositivityTheory_KB_sChain
import Theorems.hex_eb.hex_f2.Thm_PositivityTheory_KB_sEv
import Theorems.hex_08.hex_27.Thm_PositivityTheory_KB_sGap_of
import Theorems.hex_f3.hex_7f.Thm_PositivityTheory_KB_sHecke
import Theorems.hex_1e.hex_ce.Thm_PositivityTheory_KB_sHt_of
import Theorems.hex_2c.hex_d4.Thm_PositivityTheory_KB_sInv
import Theorems.hex_03.hex_4d.Thm_PositivityTheory_KB_sLoc
import Theorems.hex_a1.hex_66.Thm_PositivityTheory_KB_sMean_of
import Theorems.hex_1f.hex_d5.Thm_PositivityTheory_KB_sMom
import Theorems.hex_59.hex_1f.Thm_PositivityTheory_KB_sPU
import Theorems.hex_0e.hex_73.Thm_PositivityTheory_KB_sPrime_of
import Theorems.hex_3c.hex_fa.Thm_PositivityTheory_KB_sPsi
import Theorems.hex_3e.hex_94.Thm_PositivityTheory_KB_sStab
import Theorems.hex_41.hex_88.Thm_PositivityTheory_KB_sStokes_of
import Theorems.hex_97.hex_45.Thm_PositivityTheory_KB_sSurj_of
import Theorems.hex_fd.hex_a9.Thm_PositivityTheory_KB_sWhit
import Theorems.hex_2a.hex_29.Thm_PositivityTheory_KB_sWtOdd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : BStarOdd :=
  sBStarOdd_of sChain sSep' sBridge sStab
    (sSurj_of sPrime_of sHecke sHt_of sPU sMom sWhit sCen sGap_of sLoc sMean_of sInv)
    (sWtOdd_of sChain sEv sPsi sStokes_of)
end PositivityTheory.KB
