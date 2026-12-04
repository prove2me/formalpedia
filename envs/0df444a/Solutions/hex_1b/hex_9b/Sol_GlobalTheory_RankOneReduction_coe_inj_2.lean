-- Prove2me | solution 2 for GlobalTheory.RankOneReduction.coe_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:16.483031+00:00
-- url     : https://prove2.me/submissions/0bd15ca3-03c0-49fb-9e27-eb65991d2884

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
namespace GlobalTheory.RankOneReduction
theorem _root_.solution {a b : k⟦X⟧} (h : (a : k⸨X⸩) = (b : k⸨X⸩)) : a = b :=
  HahnSeries.ofPowerSeries_injective h
end GlobalTheory.RankOneReduction
