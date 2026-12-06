-- Prove2me | Definitions.hex_c7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineInverse
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineInverse
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:16.70691+00:00
-- url     : https://prove2.me/theorems/c7888590-62b9-519c-9393-6fb576052aa4
-- title:
--   Line Inverse
-- statement:
--   Definitions and structural lemmas for Line Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineInverse.lean

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyLineUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
namespace GlobalTheory.CompanionTheory.RmHol
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RmHol


