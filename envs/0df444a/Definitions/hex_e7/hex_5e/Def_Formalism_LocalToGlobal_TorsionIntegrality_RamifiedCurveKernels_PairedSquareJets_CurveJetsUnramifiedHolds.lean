-- Prove2me | Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:06:44.035449+00:00
-- url     : https://prove2.me/theorems/e75eba72-6e92-4c32-9972-e5873edacc6b
-- title:
--   Curve Jets Unramified Holds
-- statement:
--   Definitions and structural lemmas for Curve Jets Unramified Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveJetsUnramifiedHolds.lean

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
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
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
namespace InflationOneCocycles
end InflationOneCocycles
open InflationOneCocycles
end Formalism.L2.Th1.G


