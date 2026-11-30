-- Prove2me | Definitions.hex_33.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpen
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:04:01.67364+00:00
-- url     : https://prove2.me/theorems/33d478fa-6de9-5915-b774-7d00ae21de2d
-- title:
--   Positive Cone Is Open
-- statement:
--   Definitions and structural lemmas for Positive Cone Is Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeIsOpen.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ConeHaar.OpenCone
variable {n : ℕ}
end GlobalTheory.CompanionTheory.ConeHaar.OpenCone
namespace GlobalTheory.CompanionTheory.ConeHaar
open OpenCone
end GlobalTheory.CompanionTheory.ConeHaar


