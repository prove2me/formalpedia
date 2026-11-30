-- Prove2me | Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:25.228051+00:00
-- url     : https://prove2.me/theorems/8ea69ba0-5faf-57dc-a473-9e891d9d3cf2
-- title:
--   Trace Mul Conj Transpose
-- statement:
--   Definitions and structural lemmas for Trace Mul Conj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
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
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
def fr (N : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖N a b‖ ^ 2
section Frobenius
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
end Frobenius
def bnd (M : ℝ) (n : ℕ) : ℝ := M * (2 * M * n + n + 1) + 2 * M * n + 1
def cmp (M : ℝ) (n : ℕ) : ℝ := M * (2 + M ^ 2 * (n : ℝ) ^ 2)
end GlobalTheory.CompanionTheory.SuppBound


