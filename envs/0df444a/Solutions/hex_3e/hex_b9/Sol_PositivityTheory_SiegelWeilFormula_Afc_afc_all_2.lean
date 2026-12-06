-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Afc.afc_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:15.990574+00:00
-- url     : https://prove2.me/submissions/ee600060-b2b3-41ee-a206-bd1abebf348c

import Definitions.hex_4e.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_GramExtendZeroEmbedded
import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Definitions.hex_75.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_CongUnip
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_JointT
import Theorems.hex_3e.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_Afc_fcConj_of
import Theorems.hex_18.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Afc_orbRes
import Theorems.hex_8a.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Afc_uEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution : OrbRes ∧ UEx ∧ (AuxiliaryPrimeFunction → FcConj) := ⟨orbRes, uEx, fcConj_of⟩
end PositivityTheory.SiegelWeilFormula.Afc
