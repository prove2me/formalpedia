-- Prove2me | Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartDatumLevelPrimeInvariantMulLevel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartDatumLevelPrimeInvariantMulLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:36:45.551419+00:00
-- url     : https://prove2.me/theorems/1ba35aaa-38f6-5617-8203-c2b6ec5cfd1b
-- title:
--   Chart Datum Level Prime Invariant Mul Level
-- statement:
--   Definitions and structural lemmas for Chart Datum Level Prime Invariant Mul Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartDatumLevelPrimeInvariantMulLevel.lean

import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
import Definitions.hex_85.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatAtRep
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV.PhiTLev
end GlobalTheory.TwV.PhiTLev


