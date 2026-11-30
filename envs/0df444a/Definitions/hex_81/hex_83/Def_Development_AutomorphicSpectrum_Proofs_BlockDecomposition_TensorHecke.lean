-- Prove2me | Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHecke
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHecke
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:36.069702+00:00
-- url     : https://prove2.me/theorems/8183489f-9b04-58ae-8aec-40b6a323d133
-- title:
--   Tensor Hecke
-- statement:
--   Definitions and structural lemmas for Tensor Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorHecke.lean

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.TensHkSum
open PositivityTheory.Rg.BcB.F.Tail.PExp
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end GlobalTheory.CompanionTheory.TensHkSum
end


