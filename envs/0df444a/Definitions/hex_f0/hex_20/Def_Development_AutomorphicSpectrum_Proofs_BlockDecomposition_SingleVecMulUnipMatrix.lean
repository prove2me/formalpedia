-- Prove2me | Definitions.hex_f0.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleVecMulUnipMatrix
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleVecMulUnipMatrix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:05:54.576669+00:00
-- url     : https://prove2.me/theorems/f020ad1b-5de7-4314-855a-eea97701339d
-- title:
--   Single Vec Mul Unip Matrix
-- statement:
--   Definitions and structural lemmas for Single Vec Mul Unip Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
  GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Rs.An
namespace GlobalTheory.CompanionTheory.SiegelEscape
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end GlobalTheory.CompanionTheory.SiegelEscape
end


