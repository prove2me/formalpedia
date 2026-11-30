-- Prove2me | Definitions.hex_79.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformTwistedInvarianceOnBall
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformTwistedInvarianceOnBall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:39:50.097885+00:00
-- url     : https://prove2.me/theorems/799a3f56-a81d-52cd-b66a-f00e20f97f4f
-- title:
--   Uniform Twisted Invariance On Ball
-- statement:
--   Definitions and structural lemmas for Uniform Twisted Invariance On Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformTwistedInvarianceOnBall.lean

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
namespace GlobalTheory.CompanionTheory.MirFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.MirFourier
end


