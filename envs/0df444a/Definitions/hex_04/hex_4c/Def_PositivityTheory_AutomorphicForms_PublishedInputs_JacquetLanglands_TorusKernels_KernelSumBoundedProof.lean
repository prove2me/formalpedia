-- Prove2me | Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:07.440798+00:00
-- url     : https://prove2.me/theorems/044cb046-a2a1-4662-bb58-15711907697c
-- title:
--   Kernel Sum Bounded Proof
-- statement:
--   Definitions and structural lemmas for Kernel Sum Bounded Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSumBoundedProof.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
namespace UpperTheory.Esk
namespace KernelSumBound
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
end KernelSumBound
end UpperTheory.Esk


