-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.der_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:58.116864+00:00
-- url     : https://prove2.me/submissions/caaff0a8-bfe5-4032-a6ae-496ce9821e32

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_f9.hex_46.Thm_P2M_Formalism_CohomologicalDescent_LR_rowDiv_zero__7c46d3998445
import Theorems.hex_be.hex_87.Thm_Formalism_CohomologicalDescent_LR_rowDiv_succ
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r n : ℕ} (a b : Fin r) (hab : a ≠ b) (k : ℕ) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    rowDiv ℚ a b k f = ((k.factorial : ℚ)⁻¹) • ((der r n a b : Module.End ℚ _) ^ k) f := by
  induction k generalizing f with
  | zero => simp [rowDiv_zero']
  | succ k ih =>
    have h := rowDiv_succ a b k f
    simp only [hab, if_false, sub_zero] at h
    rw [ih] at h
    have h3 := congrArg (fun x => (((k + 1 : ℕ) : ℚ)⁻¹) • x) h
    beta_reduce at h3
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3
    rw [h3, smul_smul, pow_succ, Module.End.mul_apply, Nat.factorial_succ]
    congr 1
    push_cast
    rw [mul_inv]
end Formalism.CohomologicalDescent.LR
