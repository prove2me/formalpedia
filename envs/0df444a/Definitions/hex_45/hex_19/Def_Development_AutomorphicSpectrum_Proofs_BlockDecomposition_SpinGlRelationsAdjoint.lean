-- Prove2me | Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjoint
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:00.731753+00:00
-- url     : https://prove2.me/theorems/4519367d-ec7c-5d13-a46e-5a357e6202dc
-- title:
--   Spin Gl Relations Adjoint
-- statement:
--   Definitions and structural lemmas for Spin Gl Relations Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinGlRelationsAdjoint.lean

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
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
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.RealCount.SpinRel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def quadM (c : Fin n → Fin n → Matrix ι ι ℂ) (a b : Fin n) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ∑ e, c a e * c e b
end GlobalTheory.CompanionTheory.RealCount.SpinRel


