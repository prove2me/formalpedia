-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.finG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:36:21.368255+00:00
-- url     : https://prove2.me/submissions/1939312f-abb7-459f-b4a1-013bec0aa0f6

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGCls
import Definitions.hex_24.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGTest
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Definitions.hex_07.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_FinG
import Theorems.hex_34.hex_c2.Thm_P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc
import Theorems.hex_17.hex_39.Thm_UpperTheory_V_Z_Sym_Glob_finG_cls
import Theorems.hex_09.hex_39.Thm_UpperTheory_V_Z_Sym_Glob_finG_cls_of
import Theorems.hex_fd.hex_2d.Thm_UpperTheory_V_Z_Sym_Glob_finG_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.FinG := by
  intro F _ _ Δ D hD V _ _ ch B s hB
  haveI := hD.real
  refine ⟨⟨?_, finG_stab' hD hB⟩, finG_test hD hB⟩
  rw [hB.U]
  exact finG_cls_of hD B.ι (finG_cls hD.neg B.ι hB.ι)
end UpperTheory.V.Z.Sym.Glob
