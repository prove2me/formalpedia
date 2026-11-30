-- Prove2me | Definitions.hex_03.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_TensorSumSingleEval
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_TensorSumSingleEval
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:52.974386+00:00
-- url     : https://prove2.me/theorems/03975813-baf7-508b-a072-d5a0989920ff
-- title:
--   Tensor Sum Single Eval
-- statement:
--   Definitions and structural lemmas for Tensor Sum Single Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/TensorSumSingleEval.lean

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
section Free
variable {LL D ι : Type} [Field LL] [AddCommGroup D] [Module LL D] [Fintype ι] [DecidableEq ι]
def evK (i : ι) : (ι → LL) ⊗[LL] D →ₗ[LL] D :=
  (TensorProduct.lid LL D).toLinearMap ∘ₗ LinearMap.rTensor D (LinearMap.proj i)
end Free
end Formalism.MainNotions.N.Ln03.K8


