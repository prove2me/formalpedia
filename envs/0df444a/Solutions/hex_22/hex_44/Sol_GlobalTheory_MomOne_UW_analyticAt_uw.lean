-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.analyticAt_uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:00.422439+00:00
-- url     : https://prove2.me/submissions/aeb080d5-5583-4c28-828d-2cd3bb304e33

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_MomOne_UW_analyticAt_x_of_not_mem_lattice
import Theorems.hex_e4.hex_87.Thm_GlobalTheory_MomOne_UW_analyticAt_y
import Theorems.hex_9f.hex_2d.Thm_GlobalTheory_MomOne_UW_u_ev
import Theorems.hex_c3.hex_ac.Thm_GlobalTheory_MomOne_UW_w_ev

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
theorem _root_.solution {z : ℂ} (hz : z ∉ M.L.lattice) (hy : M.y z ≠ 0) :
    AnalyticAt ℂ M.u z ∧ AnalyticAt ℂ M.w z := by
  have hx := analyticAt_x_of_not_mem_lattice M hz
  have hy' := analyticAt_y M hz
  refine ⟨?_, ?_⟩
  · exact (hx.neg.div hy' hy).congr (u_ev M hz).symm
  · exact ((analyticAt_const (v := (-1 : ℂ))).div hy' hy).congr (w_ev M hz).symm
end GlobalTheory.MomOne.UW
