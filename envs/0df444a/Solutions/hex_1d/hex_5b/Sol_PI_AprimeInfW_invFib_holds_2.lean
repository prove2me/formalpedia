-- Prove2me | solution 2 for PI.AprimeInfW.invFib_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:42.653942+00:00
-- url     : https://prove2.me/submissions/126f3206-87af-4093-b368-f89ae3cd490a

import Mathlib
import Definitions.hex_ca.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdCoord
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Theorems.hex_16.hex_e0.Thm_PI_AprimeInfW_sdTestI_holds
import Theorems.hex_6a.hex_2d.Thm_PI_AprimeInfW_invFib_of
import Theorems.hex_90.hex_42.Thm_PI_AprimeInfW_sdInvG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
namespace PI.AprimeInfW
theorem _root_.solution : InvFib := invFib_of (sdInvG_of sdTestI_holds)
end PI.AprimeInfW
