-- Prove2me | Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvPhiSeriesSubNsmulEqDiv
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvPhiSeriesSubNsmulEqDiv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:03:15.851605+00:00
-- url     : https://prove2.me/theorems/6ebae61f-5f22-4810-bb9e-87d33a3c6f1d
-- title:
--   Exp Mv Phi Series Sub Nsmul Eq Div
-- statement:
--   Definitions and structural lemmas for Exp Mv Phi Series Sub Nsmul Eq Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpMvPhiSeriesSubNsmulEqDiv.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
namespace GlobalTheory.ExpLogShift
open MvPowerSeries
end GlobalTheory.ExpLogShift


