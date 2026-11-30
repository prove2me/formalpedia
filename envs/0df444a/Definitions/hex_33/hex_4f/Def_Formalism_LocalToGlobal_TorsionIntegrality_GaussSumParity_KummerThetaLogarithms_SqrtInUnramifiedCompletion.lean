-- Prove2me | Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:55:54.23187+00:00
-- url     : https://prove2.me/theorems/334f4f45-9234-4f54-99e2-65a90c449ddb
-- title:
--   Sqrt In Unramified Completion
-- statement:
--   Definitions and structural lemmas for Sqrt In Unramified Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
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
namespace Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
namespace GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
def rt (dK : ℕ) : ℂ := Complex.I * ((Real.sqrt dK : ℝ) : ℂ)
end GaussNormEstimates
open GaussNormEstimates
end Formalism.L2.Th1.D


