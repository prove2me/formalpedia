-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.FFTSteps.CA.subR_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:22.833434+00:00
-- url     : https://prove2.me/submissions/bb663651-b29c-4174-bb93-4353c5c5be6d

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
theorem solution (u : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) : subR (n := n) u (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
