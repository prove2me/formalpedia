-- Prove2me | solution 1 for GlobalTheory.MomTop.jetMoments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:48:40.015772+00:00
-- url     : https://prove2.me/submissions/0e24818c-e3d8-4a49-8401-2475721b1c36

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetMomentsOfUnitPeriod
import Definitions.hex_ec.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqAndAlg
import Definitions.hex_79.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeFactsAll
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitPeriodTranslatesMomentsFiniteStatement
import Definitions.hex_0e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMoments
import Theorems.hex_11.hex_17.Thm_GlobalTheory_MomEq_eq_and_alg
import Theorems.hex_6a.hex_8b.Thm_GlobalTheory_MomLat_latticeFactsAll
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_MomT_jetMoments_of_unitPeriod
import Theorems.hex_ee.hex_c4.Thm_GlobalTheory_T_unitPeriodTranslates_moments_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomTop
namespace GlobalTheory.MomTop
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.JetMoments :=
  GlobalTheory.MomT.jetMoments_of_unitPeriod
    (GlobalTheory.T.unitPeriodTranslates_moments_finite GlobalTheory.MomEq.eq_and_alg.1 GlobalTheory.MomEq.eq_and_alg.2)
    GlobalTheory.MomEq.eq_and_alg.1 GlobalTheory.MomLat.latticeFactsAll
end GlobalTheory.MomTop
