-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.locTau
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:39:36.69186+00:00
-- url     : https://prove2.me/submissions/85a1c4a6-dfa7-4dd4-9402-a6da32a24992

import Definitions.hex_20.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetSecondCayleyBlockNe
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Definitions.hex_fb.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LamTrace
import Definitions.hex_fa.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SingularTestsKillVacuum
import Definitions.hex_28.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_Crux
import Definitions.hex_53.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocTau
import Theorems.hex_17.hex_5f.Thm_PositivityTheory_Rg_Sw_HSt_asmLT
import Theorems.hex_f4.hex_27.Thm_PositivityTheory_Rg_Sw_HSt_lt1
import Theorems.hex_a0.hex_7f.Thm_PositivityTheory_Rg_Sw_HSt_lt2
import Theorems.hex_4d.hex_57.Thm_PositivityTheory_Rg_Sw_HSt_lt3
import Theorems.hex_b3.hex_b4.Thm_PositivityTheory_Rg_Sw_HSt_crux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
theorem solution : LocTau := by
  exact asmLT lt1 lt2 lt3 crux

