-- Prove2me | solution 2 for GlobalTheory.UnipotentFibration.pair_smul_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:38.171733+00:00
-- url     : https://prove2.me/submissions/cafd86c3-5a09-44ab-a7d3-a8d2ad8002b6

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
theorem solution (g : pairGroup P N hnorm) (z : N × G) :
    (g • z).2 = (g.1.2 : G) * z.2 := by 
  rfl
