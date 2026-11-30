-- Prove2me | Definitions.hex_96.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:34.787663+00:00
-- url     : https://prove2.me/theorems/96e6ae04-e940-5711-93da-e8612df16e88
-- title:
--   Norm Degree Step Zero
-- statement:
--   Definitions and structural lemmas for Norm Degree Step Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormDegreeStepZero.lean

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CentralizerCmFieldInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Decomp
end GlobalTheory.CompanionTheory.Ar.Decomp


