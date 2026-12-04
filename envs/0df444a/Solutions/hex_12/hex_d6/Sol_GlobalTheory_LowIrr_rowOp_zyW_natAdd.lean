-- Prove2me | solution 1 for GlobalTheory.LowIrr.rowOp_zyW_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:09:35.315659+00:00
-- url     : https://prove2.me/submissions/c4b57412-f524-47b8-83c2-5285b8bb73da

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
theorem solution (P Q R S : ℕ) (c d : Fin S) :
    GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) (Fin.natAdd R c) (Fin.natAdd R d) =
      GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d := by
  simp [GlobalTheory.Capelli.rowOp, zyW, yS, finSumFinEquiv_symm_apply_natAdd]
