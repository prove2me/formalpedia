-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmLift.plusPart_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:59.859405+00:00
-- url     : https://prove2.me/submissions/e14e2003-afdd-4ec7-91bc-ba7edc87e2d4

import Mathlib
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentative
import Theorems.hex_7b.hex_65.Thm_GlobalTheory_FockDeg_fockAct1_eq
import Theorems.hex_d2.hex_e3.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerLeftFactor_eq_zero_of_isPC
import Theorems.hex_b8.hex_3a.Thm_GlobalTheory_FockDeg_omAct_eq_parts
import Theorems.hex_42.hex_3e.Thm_GlobalTheory_JointHarm_fockAct1_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FockAlg.HarmLift
theorem _root_.solution {Z : Mat p q} (hZ : IsPC Z) (Q : Pol p q r s) :
    plusPart (fockAct1 p q r s Z) Q = fockAct1 p q r s Z Q - minusPart (fockAct1 p q r s Z) Q := by
  rw [fockAct1_eq, omAct_eq_parts (lineMatrixKroneckerLeftFactor_eq_zero_of_isPC hZ) Q, add_sub_cancel_right]
end GlobalTheory.FockAlg.HarmLift
