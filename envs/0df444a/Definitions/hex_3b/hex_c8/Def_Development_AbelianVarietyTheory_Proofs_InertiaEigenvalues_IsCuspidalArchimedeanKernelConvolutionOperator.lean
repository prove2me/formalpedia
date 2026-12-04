-- Prove2me | Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperator
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalArchimedeanKernelConvolutionOperator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:09:15.31748+00:00
-- url     : https://prove2.me/theorems/3bc876a9-c97f-58f1-894b-9ef56741c716
-- title:
--   Is Cuspidal Archimedean Kernel Convolution Operator
-- statement:
--   Definitions and structural lemmas for Is Cuspidal Archimedean Kernel Convolution Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalArchimedeanKernelConvolutionOperator.lean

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
namespace GlobalTheory.JSW.KerCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.JSW.KerCusp
namespace GlobalTheory.JSW
end GlobalTheory.JSW


