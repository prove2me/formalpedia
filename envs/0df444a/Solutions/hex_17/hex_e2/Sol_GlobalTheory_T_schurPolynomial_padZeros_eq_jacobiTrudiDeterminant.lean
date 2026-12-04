-- Prove2me | solution 1 for GlobalTheory.T.schurPolynomial_padZeros_eq_jacobiTrudiDeterminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:37:38.504186+00:00
-- url     : https://prove2.me/submissions/fe7bd441-0bc1-45f0-af49-8c0695b689bc

import Mathlib
import Definitions.hex_dc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminant
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement
import Theorems.hex_8d.hex_e3.Thm_GlobalTheory_JSW_schur_padTo_eq_jtDet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m n : ℕ} (hmn : m ≤ n) (l : Fin m → ℕ),
    GlobalTheory.JSW.schur n (GlobalTheory.JSW.padTo hmn l) = GlobalTheory.JSW.jtDet m (fun k => MvPolynomial.hsymm (Fin n) ℤ k) l := by
  first | exact @GlobalTheory.JSW.schur_padTo_eq_jtDet | exact GlobalTheory.JSW.schur_padTo_eq_jtDet | (intros; apply GlobalTheory.JSW.schur_padTo_eq_jtDet <;> assumption)
end _root_.GlobalTheory.T
