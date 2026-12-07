-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.ctSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:28:58.781351+00:00
-- url     : https://prove2.me/submissions/78613c89-9e3c-4ce7-b3a8-d000aa457ccb

import Definitions.hex_15.hex_3f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IndepDom
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Definitions.hex_bd.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PsiTContPer
import Definitions.hex_5a.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SecUnfOfCLaw
import Definitions.hex_91.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOf
import Theorems.hex_cc.hex_36.Thm_PositivityTheory_SiegelWeilFormula_Act_absConv
import Theorems.hex_90.hex_77.Thm_PositivityTheory_SiegelWeilFormula_Act_cptDom
import Theorems.hex_ba.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_Act_ctSplit_of_parts
import Theorems.hex_62.hex_32.Thm_PositivityTheory_SiegelWeilFormula_Act_firstEq
import Theorems.hex_f5.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_Act_indepDom
import Theorems.hex_92.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_Act_secLaw_of
import Theorems.hex_16.hex_3f.Thm_PositivityTheory_SiegelWeilFormula_Act_secUnf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act
namespace PositivityTheory.SiegelWeilFormula.Act
theorem _root_.solution : AuxiliaryPrimeFunction → CoefEx → CTSplit := fun _ _ =>
  ctSplit_of_parts indepDom cptDom absConv firstEq (secLaw_of (secUnf_of absConv))
end PositivityTheory.SiegelWeilFormula.Act
