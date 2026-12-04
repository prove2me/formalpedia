-- Prove2me | solution 1 for GlobalTheory.CobEdges.up_unit_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:19.023506+00:00
-- url     : https://prove2.me/submissions/04b56a0f-0997-4930-b212-be858023241d

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_58.hex_f8.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_swapVariableGroups
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_CobEdges_up_unit
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CobEdges_up_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {B O Q : Type} [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] {θ : B →+* O} {d : ℕ}
  {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
namespace GlobalTheory.CobEdges
theorem _root_.solution (hL : IsLift θ μ) :
    op (up Q μ) (fun _ => 0) (fun i => (X i : MvPowerSeries (Fin d) Q)) = fun i => X i := by
  funext i
  unfold op
  rw [← up_comm hL i, powerSeriesEvalTwoGroups_swapVariableGroups _ (fun _ => map_zero _) (fun _ => constantCoeff_X _)]
  exact congrFun (up_unit hL) i
end GlobalTheory.CobEdges
