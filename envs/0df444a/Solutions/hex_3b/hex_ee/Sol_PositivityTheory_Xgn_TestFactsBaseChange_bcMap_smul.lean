-- Prove2me | solution 1 for PositivityTheory.Xgn.TestFactsBaseChange.bcMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:30.139878+00:00
-- url     : https://prove2.me/submissions/db26a47f-eda0-4279-ae6a-0378123193c6

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange
namespace PositivityTheory.Xgn.TestFactsBaseChange
theorem _root_.solution {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C] (ι : Type) (a : Ω) (x : ι → Ω) :
    bcMap Ω C ι (a • x) = algebraMap Ω C a • bcMap Ω C ι x := by
  rw [map_smul, algebraMap_smul]
end PositivityTheory.Xgn.TestFactsBaseChange
