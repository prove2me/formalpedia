-- Prove2me | Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
-- name    : Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:37:35.235929+00:00
-- url     : https://prove2.me/theorems/bd27f3e4-df86-44de-85a6-e6606808163e
-- title:
--   HCoef Lim
-- statement:
--   Definitions and structural lemmas for HCoef Lim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/HCoefLim.lean

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
def P (s : ℝ) : ℝ := 25 + 57 * s + 40 * s ^ 2 + 8 * s ^ 3
end Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas


