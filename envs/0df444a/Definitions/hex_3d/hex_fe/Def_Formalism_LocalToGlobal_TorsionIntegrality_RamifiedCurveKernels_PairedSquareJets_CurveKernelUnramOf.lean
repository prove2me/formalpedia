-- Prove2me | Definitions.hex_3d.hex_fe.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveKernelUnramOf
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveKernelUnramOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:56.378751+00:00
-- url     : https://prove2.me/theorems/3dfea29a-3389-4328-94d1-2a020f487942
-- title:
--   Curve Kernel Unram Of
-- statement:
--   Definitions and structural lemmas for Curve Kernel Unram Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveKernelUnramOf.lean

import Definitions.hex_b4.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementU
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (jetPair)
open WeierstrassCurveSeries
end Formalism.L2.Th1.G


