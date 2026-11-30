-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.meromorphic_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:36.943899+00:00
-- url     : https://prove2.me/submissions/d775f0c5-f1f5-4c96-96a2-d62851888bd1

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_2d.hex_01.Thm_GlobalTheory_MomOne_UW_meromorphic_x

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution : Meromorphic M.y := by
  have := meromorphic_x M
  show Meromorphic (fun t => (℘'[M.L] t / M.c ^ 3 - M.ι.symm M.W.a₁ * M.x t - M.ι.symm M.W.a₃) / 2)
  fun_prop
end GlobalTheory.MomOne.UW
