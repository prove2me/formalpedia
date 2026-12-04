-- Prove2me | Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:46:12.327035+00:00
-- url     : https://prove2.me/theorems/8197db2a-bc2e-59d0-a77a-765ea6471884
-- title:
--   Rapidly Decreasing Kernel Mul Adjoint Conj Coefficient
-- statement:
--   Definitions and structural lemmas for Rapidly Decreasing Kernel Mul Adjoint Conj Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
namespace GlobalTheory.JSW
namespace RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end RapidCoef
end GlobalTheory.JSW


