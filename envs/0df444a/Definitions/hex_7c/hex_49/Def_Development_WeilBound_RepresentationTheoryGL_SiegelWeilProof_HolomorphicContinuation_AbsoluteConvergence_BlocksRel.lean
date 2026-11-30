-- Prove2me | Definitions.hex_7c.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:06:28.452882+00:00
-- url     : https://prove2.me/theorems/7c497f11-1c13-5b2d-86ab-2a3eb8bed9c5
-- title:
--   Blocks Rel
-- statement:
--   Definitions and structural lemmas for Blocks Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BlocksRel.lean

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
namespace PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {n : ℕ}
def dg (X : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((Real.exp (s * X j) : ℝ) : ℂ)
end PositivityTheory.Rg.Sw.AbsSt.DF


