-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RealCount.continuous_unitary_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:57.246584+00:00
-- url     : https://prove2.me/submissions/e6f5c2f3-fdf0-4c50-9c0b-79c1c05835e3

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}
theorem solution :
    Continuous fun k : Matrix.unitaryGroup (Fin n) ℂ => k⁻¹ := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.unitaryGroup; first | fun_prop | continuity | measurability | simp_all | aesop)
