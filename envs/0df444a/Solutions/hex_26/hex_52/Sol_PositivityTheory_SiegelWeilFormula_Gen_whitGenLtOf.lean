-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.whitGenLtOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:34.636503+00:00
-- url     : https://prove2.me/submissions/698258ef-1a4c-431a-af15-1a27f51fe3ce

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_06.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SiegelDensitiesLowAOf
import Definitions.hex_54.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_WXMain
import Theorems.hex_d9.hex_d0.Thm_PositivityTheory_SiegelWeilFormula_Gen_W_whitGenLtOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Gen
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gen.LocFin2 → PositivityTheory.SiegelWeilFormula.Gen.UnrWhit →
    PositivityTheory.SiegelWeilFormula.Gen.RealWhit → PositivityTheory.SiegelWeilFormula.Gen.FactorX → PositivityTheory.PfSWUS.HMass.SiegelDensitiesLowA →
    PositivityTheory.SiegelWeilFormula.Gen.WhitGenLt :=
  PositivityTheory.SiegelWeilFormula.Gen.W.whitGenLtOf
end PositivityTheory.SiegelWeilFormula.Gen
