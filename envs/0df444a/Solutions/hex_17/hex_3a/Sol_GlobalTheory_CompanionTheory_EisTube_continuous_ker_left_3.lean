-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.EisTube.continuous_ker_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:10.247652+00:00
-- url     : https://prove2.me/submissions/19920794-2333-4d0e-a267-4347304d1594

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableExpNegSumAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTube
theorem solution {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Continuous (fun z : ι → ℂ => ker z t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ker; first | fun_prop | continuity | measurability | simp_all | aesop)
