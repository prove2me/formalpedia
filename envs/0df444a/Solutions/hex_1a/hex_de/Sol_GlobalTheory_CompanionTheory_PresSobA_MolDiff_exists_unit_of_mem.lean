-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresSobA.MolDiff.exists_unit_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:33:16.321796+00:00
-- url     : https://prove2.me/submissions/2c0ac791-d7e2-4fb1-ad64-d544c3d5e6b2

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_02.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolDiff
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresSobA.MolDiff
theorem _root_.solution {g : Mat n} (h : g ∈ GLs n) : ∃ y : G n, y.val = g := by
  have : IsUnit g := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy⟩
end GlobalTheory.CompanionTheory.PresSobA.MolDiff
