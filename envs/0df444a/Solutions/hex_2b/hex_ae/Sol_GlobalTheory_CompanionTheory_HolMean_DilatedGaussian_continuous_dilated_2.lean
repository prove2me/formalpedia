-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HolMean.DilatedGaussian.continuous_dilated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:54:35.730716+00:00
-- url     : https://prove2.me/submissions/25da83e8-6030-445a-b647-1a2a7ba8a039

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
