-- Prove2me | solution 1 for GlobalTheory.LowIrr.rowOp_zyW_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:09:35.112166+00:00
-- url     : https://prove2.me/submissions/de64aff7-45cd-4008-928e-6b20acf2a6b7

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
theorem solution (P Q R S : ℕ) (c d : Fin R) :
    GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) (Fin.castAdd S c) (Fin.castAdd S d) =
      GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d := by
  simp [GlobalTheory.Capelli.rowOp, zyW, zR, finSumFinEquiv_symm_apply_castAdd]
