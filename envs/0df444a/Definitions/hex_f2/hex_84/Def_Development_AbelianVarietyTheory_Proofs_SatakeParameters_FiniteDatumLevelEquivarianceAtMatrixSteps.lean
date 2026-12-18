-- Prove2me | Definitions.hex_f2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixSteps
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixSteps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T22:49:15.227917+00:00
-- url     : https://prove2.me/theorems/f284e610-064e-5968-a318-c5a73265cec4
-- title:
--   Finite Datum Level Equivariance At Matrix Steps
-- statement:
--   Definitions and structural lemmas for Finite Datum Level Equivariance At Matrix Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumLevelEquivarianceAtMatrixSteps.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointMulLevelSameDecorationStatement
import Definitions.hex_08.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelMovedPointFramesMatrixStepsStatement
import Definitions.hex_52.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV
end GlobalTheory.TwV
end


