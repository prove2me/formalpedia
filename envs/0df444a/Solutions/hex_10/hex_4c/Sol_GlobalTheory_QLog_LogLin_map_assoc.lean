-- Prove2me | solution 1 for GlobalTheory.QLog.LogLin.map_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:18.665601+00:00
-- url     : https://prove2.me/submissions/9297782e-6bff-4315-90ca-c85ea007a899

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_fe.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPart
import Theorems.hex_23.hex_a7.Thm_GlobalTheory_QLog_LogLin_map_op
import Theorems.hex_de.hex_4d.Thm_GlobalTheory_QLog_LogLin_map_threeGroupsFirstVariables
import Theorems.hex_43.hex_1d.Thm_GlobalTheory_QLog_LogLin_map_threeGroupsSecondVariables
import Theorems.hex_46.hex_c8.Thm_GlobalTheory_QLog_LogLin_map_threeGroupsThirdVariables
import Theorems.hex_44.hex_07.Thm_GlobalTheory_CobEdges_op_const
import Theorems.hex_00.hex_83.Thm_GlobalTheory_CobSymCoc_map_op
import Theorems.hex_3f.hex_e2.Thm_GlobalTheory_CobSymCoc_map_threeGroupsFirstVariables
import Theorems.hex_96.hex_10.Thm_GlobalTheory_CobSymCoc_map_threeGroupsSecondVariables
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_CobSymCoc_map_threeGroupsThirdVariables
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_48.hex_23.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsFirstVariables
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsSecondVariables
import Theorems.hex_93.hex_b9.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsThirdVariables
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_Katz_CobCob_op_const
import Theorems.hex_17.hex_b8.Thm_GlobalTheory_LawUp_map_op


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
theorem _root_.solution (h : R →+* S) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ i, constantCoeff (μ i) = 0) (ha : op μ (op μ x1 x2) x3 = op μ x1 (op μ x2 x3)) :
    op (fun i => map h (μ i)) (op (fun i => map h (μ i)) x1 x2) x3 =
      op (fun i => map h (μ i)) x1 (op (fun i => map h (μ i)) x2 x3) := by
  have h12 := CobCob.op_const hc (CobCob.constantCoeff_threeGroupsFirstVariables (R := R) (d := d)) CobCob.constantCoeff_threeGroupsSecondVariables
  have h23 := CobCob.op_const hc (CobCob.constantCoeff_threeGroupsSecondVariables (R := R) (d := d)) CobCob.constantCoeff_threeGroupsThirdVariables
  rw [← map_threeGroupsFirstVariables h, ← map_threeGroupsSecondVariables h, ← map_threeGroupsThirdVariables h, map_op h μ CobCob.constantCoeff_threeGroupsFirstVariables CobCob.constantCoeff_threeGroupsSecondVariables,
    map_op h μ CobCob.constantCoeff_threeGroupsSecondVariables CobCob.constantCoeff_threeGroupsThirdVariables, map_op h μ h12 CobCob.constantCoeff_threeGroupsThirdVariables,
    map_op h μ CobCob.constantCoeff_threeGroupsFirstVariables h23, ha]
end GlobalTheory.QLog.LogLin
