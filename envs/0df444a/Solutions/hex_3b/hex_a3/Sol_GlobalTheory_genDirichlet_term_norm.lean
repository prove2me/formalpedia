-- Prove2me | solution 1 for GlobalTheory.genDirichlet_term_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:12.313916+00:00
-- url     : https://prove2.me/submissions/61d88cb0-4817-45f3-93ba-a8151038f4e5

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (a l : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    ‖(a : ℂ) * Complex.exp (-(l : ℂ) * z)‖ = a * Real.exp (-l * z.re) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg ha]
  congr 2
  simp
end GlobalTheory
