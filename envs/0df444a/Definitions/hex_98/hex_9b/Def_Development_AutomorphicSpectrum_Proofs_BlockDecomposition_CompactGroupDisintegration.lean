-- Prove2me | Definitions.hex_98.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegration
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:17:59.83618+00:00
-- url     : https://prove2.me/theorems/989b8e5b-88b1-5922-92ee-0f263b5feace
-- title:
--   Compact Group Disintegration
-- statement:
--   Definitions and structural lemmas for Compact Group Disintegration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactGroupDisintegration.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ConeHaar
end GlobalTheory.CompanionTheory.ConeHaar


