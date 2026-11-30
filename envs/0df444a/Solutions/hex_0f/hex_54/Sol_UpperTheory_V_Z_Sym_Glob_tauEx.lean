-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.tauEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:42.21072+00:00
-- url     : https://prove2.me/submissions/00b33ce0-9ab9-4e0a-bb6e-dde6cc9d607a

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_e9.hex_9c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenvalueSquare
import Definitions.hex_f6.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CubicCharpolyDiscriminant
import Definitions.hex_40.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_CharpolyThree
import Theorems.hex_e6.hex_cc.Thm_UpperTheory_Reformulated_B_CubicCharpolyDiscriminant_tauEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.TauEx :=
  _root_.UpperTheory.Reformulated.B.CubicCharpolyDiscriminant.tauEx
end UpperTheory.V.Z.Sym.Glob
