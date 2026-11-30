-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TestBump.contDiff_nsq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:09.630544+00:00
-- url     : https://prove2.me/submissions/9c56abee-8524-4171-9f24-d3ba63f7e9fc

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_e2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportSmallF
import Theorems.hex_96.hex_67.Thm_GlobalTheory_CompanionTheory_TestBump_contDiff_coordSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestBump
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.TestBump
theorem _root_.solution {n : WithTop ℕ∞} : ContDiff ℝ n (nsq : (ι → ℂ) → ℝ) :=
  ContDiff.sum fun j _ => contDiff_coordSq j
end GlobalTheory.CompanionTheory.TestBump
