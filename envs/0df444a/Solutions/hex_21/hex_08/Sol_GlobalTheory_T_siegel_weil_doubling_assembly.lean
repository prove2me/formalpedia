-- Prove2me | solution 1 for GlobalTheory.T.siegel_weil_doubling_assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:50.841488+00:00
-- url     : https://prove2.me/submissions/1b87db62-e573-46a7-954e-eee5d81bbb36

import Mathlib
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SiegelWeilDoublingAssembly
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_79.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SiegelWeilDoublingAssemblyStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_82.hex_94.Thm_GlobalTheory_PrimIn_hypotheses3_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Hk3.HoweUnram → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent → GlobalTheory.Published.SiegelEisensteinContinuation → GlobalTheory.Published.SiegelEisensteinSimplePole → GlobalTheory.Published.UnramifiedDoublingGL → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GreenCuspidal → GlobalTheory.Published.SchurOrthogonalitySquareIntegrable → GlobalTheory.PrimIn.Hypotheses3 := by
  first | exact @GlobalTheory.PrimIn.hypotheses3_intro | exact GlobalTheory.PrimIn.hypotheses3_intro | (intros; apply GlobalTheory.PrimIn.hypotheses3_intro <;> assumption)
end _root_.GlobalTheory.T
