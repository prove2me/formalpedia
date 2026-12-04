-- Prove2me | Definitions.hex_69.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbedding
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbedding
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:14.862013+00:00
-- url     : https://prove2.me/theorems/699c4ab1-9c91-52a7-b828-8f55023efbf3
-- title:
--   Limit Node Embedding
-- statement:
--   Definitions and structural lemmas for Limit Node Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitNodeEmbedding.lean

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
namespace GlobalTheory.CompanionTheory.TreeNode
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.TreeNode
end


