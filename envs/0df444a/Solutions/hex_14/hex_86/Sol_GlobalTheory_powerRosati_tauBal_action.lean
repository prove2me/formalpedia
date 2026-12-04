-- Prove2me | solution 1 for GlobalTheory.powerRosati_tauBal_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:24.553297+00:00
-- url     : https://prove2.me/submissions/da49c432-1957-438e-ac21-a4065782d0a8

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxRosati
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
import Definitions.hex_c7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowOActOfGlobalFns
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_BoxTauLin_boxTauBal_of_linear
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_a9.hex_3c.Thm_GlobalTheory_boxRosati
import Theorems.hex_81.hex_74.Thm_GlobalTheory_powOAct_of_globalFns


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : BoxRosatiSt ∧ BoxTauBalSt ∧ PowOActSt :=
  ⟨boxRosati, BoxTauLin.boxTauBal_of_linear allSixLaws.1.globalFns,
    powOAct_of_globalFns allSixLaws.1.globalFns⟩
end GlobalTheory
