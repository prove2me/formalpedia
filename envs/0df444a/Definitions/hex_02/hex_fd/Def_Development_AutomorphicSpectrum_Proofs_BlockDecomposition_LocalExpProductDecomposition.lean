-- Prove2me | Definitions.hex_02.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalExpProductDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalExpProductDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:11:56.08402+00:00
-- url     : https://prove2.me/theorems/02fd0880-0416-430f-b439-d7936c4c8898
-- title:
--   Local Exp Product Decomposition
-- statement:
--   Definitions and structural lemmas for Local Exp Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalExpProductDecomposition.lean

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
namespace GlobalTheory.CompanionTheory.ClosedSubgroup
section Banach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
end Banach
end GlobalTheory.CompanionTheory.ClosedSubgroup


