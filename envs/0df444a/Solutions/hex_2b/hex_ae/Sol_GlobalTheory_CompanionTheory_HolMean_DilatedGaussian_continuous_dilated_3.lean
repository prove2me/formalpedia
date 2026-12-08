-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.HolMean.DilatedGaussian.continuous_dilated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:43:15.587757+00:00
-- url     : https://prove2.me/submissions/55c7b5d8-ff1a-474d-8030-0be1dd4086a9

import Mathlib
import Definitions.hex_d8.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AesmIteratedDerivReal
import Definitions.hex_1c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivIntegralGaussianExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolMean GlobalTheory.CompanionTheory.HolMean.DilatedGaussian
theorem solution (m n : ℕ) (X : Fin n → ℝ) (z : ℂ) :
    Continuous (fun v : Fin m → Fin n → ℂ => dilated m n X v z) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold dilated; first | fun_prop | continuity | measurability | simp_all | aesop)
