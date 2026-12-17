-- Prove2me | Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnLastStepLocalFactorTwistPrimeLaw
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnLastStepLocalFactorTwistPrimeLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:39:36.314386+00:00
-- url     : https://prove2.me/theorems/e24d1afc-3943-5513-a8d7-f7fa99e50a3b
-- title:
--   Column Last Step Local Factor Twist Prime Law
-- statement:
--   Definitions and structural lemmas for Column Last Step Local Factor Twist Prime Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnLastStepLocalFactorTwistPrimeLaw.lean

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_8d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesMulAdeleAtBadPrimeStatement
import Definitions.hex_40.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrimeStatement
import Definitions.hex_ba.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumFixedCongruentFrameChangeTwistPrimeStatement
import Definitions.hex_d8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevelsStatement
import Definitions.hex_33.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopRankLevelMemIntegralGLAtTwistPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TwTopQ
end GlobalTheory.TwTopQ


