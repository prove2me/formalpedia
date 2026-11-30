-- Prove2me | Definitions.hex_58.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompact
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:52:25.371386+00:00
-- url     : https://prove2.me/theorems/5885ede3-66c2-56b4-9550-d2726ae69cec
-- title:
--   Length Function Compact
-- statement:
--   Definitions and structural lemmas for Length Function Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionCompact.lean

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace GlobalTheory.CompanionTheory.LgBound
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.LgBound


