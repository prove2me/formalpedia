-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.hs_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:33.237765+00:00
-- url     : https://prove2.me/submissions/7ac993d9-d416-4987-83a0-92d67994e12f

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_nonneg
import Theorems.hex_40.hex_75.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_hs_sq_le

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
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution (y w : Mat n) (h : hs w ≤ hs y) : |fderiv ℝ hs y w| ≤ 2 * hs y := by
  have h1 := fderiv_hs_sq_le y w
  have h2 := hs_nonneg y
  have h3 : (fderiv ℝ hs y w) ^ 2 ≤ (2 * hs y) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq h3 (by linarith)
end GlobalTheory.CompanionTheory.LengthGL
