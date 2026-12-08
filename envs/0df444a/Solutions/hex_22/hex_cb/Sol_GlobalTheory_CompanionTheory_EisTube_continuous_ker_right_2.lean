-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EisTube.continuous_ker_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:52.773255+00:00
-- url     : https://prove2.me/submissions/b65ac89f-4aab-47d8-ada2-97c479fa7f1e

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
theorem solution {ι : Type} [Fintype ι] (z : ι → ℂ) : Continuous (ker z) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ker; first | fun_prop | continuity | measurability | simp_all | aesop)
