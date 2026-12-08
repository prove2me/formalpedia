-- Prove2me | solution 2 for GlobalTheory.ExpSumUniq.continuous_chr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:22.118096+00:00
-- url     : https://prove2.me/submissions/095b4116-542d-4435-b6c8-5e04964e0ef3

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
theorem solution {N : ℕ} (μ : Fin N → ℝ) : Continuous (chr μ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold chr; first | fun_prop | continuity | measurability | simp_all | aesop)
