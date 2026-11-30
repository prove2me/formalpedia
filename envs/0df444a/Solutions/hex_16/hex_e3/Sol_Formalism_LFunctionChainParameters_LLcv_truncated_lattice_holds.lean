-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LLcv.truncated_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:25.218051+00:00
-- url     : https://prove2.me/submissions/108740d5-59ac-4821-a389-b9134249eb26

import Definitions.hex_10.hex_6a.Def_Formalism_SizeWindowBrackets_LcvBaseChange
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Theorems.hex_5b.hex_c1.Thm_Formalism_LFunctionChainParameters_LLcv_muMaxDef_fractional
import Theorems.hex_e9.hex_f3.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealSmul_fg
import Theorems.hex_b0.hex_01.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muDef_fractional
import Theorems.hex_7a.hex_28.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muDef_index
import Theorems.hex_4e.hex_44.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muMaxDef_mono
import Theorems.hex_ba.hex_51.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_rkK_idealSmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LLcv
open Formalism.HN Formalism.HermitianLatticesTheory Formalism.LFunctionChainParameters.slopeLatticeData
namespace Formalism.LFunctionChainParameters.LLcv
theorem _root_.solution : Formalism.HN.CutLattice := by
  intro K V ι _ _ _ _ _ _ _ _ _ _ b X hX I hI M N' hM hM0 hN' hN'0 hrk
  have hfg := idealSmul_fg I hM
  refine ⟨?_, ?_⟩
  · rw [← muMaxDef_fractional b X hX hM hM0 hI]
    exact muMaxDef_mono b X hX hfg hN' hN'0
  · rw [muDef_index b X hX hfg hN' hN'0 (by rw [hrk, rkK_idealSmul hI]),
      muDef_fractional b X hX hM hM0 hI, rkK_idealSmul hI]
end Formalism.LFunctionChainParameters.LLcv
