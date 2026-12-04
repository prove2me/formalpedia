-- Prove2me | solution 2 for GlobalTheory.QLog.LogLin.map_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:56.329135+00:00
-- url     : https://prove2.me/submissions/e1bfa9d2-fe54-4c66-94d7-cf72ab3d515b

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_fe.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPart
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_QLog_LogLin_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CobEdges_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_CobSymCoc_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b9.hex_6d.Thm_GlobalTheory_LawUp_mvPowerSeriesMap_evalTwoGroups


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LogLin
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
namespace GlobalTheory.QLog.LogLin
theorem _root_.solution (h : R →+* S) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) {τ : Type}
    {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    op (fun i => map h (μ i)) (fun i => map h (u i)) (fun i => map h (v i)) =
      fun i => map h (op μ u v i) :=
  funext fun i => (mvPowerSeriesMap_evalTwoGroups h hu hv (μ i)).symm
end GlobalTheory.QLog.LogLin
