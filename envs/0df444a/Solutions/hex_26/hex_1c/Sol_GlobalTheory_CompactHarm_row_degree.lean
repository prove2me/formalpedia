-- Prove2me | solution 1 for GlobalTheory.CompactHarm.row_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:45:53.558056+00:00
-- url     : https://prove2.me/submissions/2d421069-9c12-44ed-94cd-3e49bd943120

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_b4.hex_8e.Thm_GlobalTheory_Harm_HighestUnique_coeff_X_mul_pderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (z : Fin k × Fin m → σ) {P : MvPolynomial σ ℂ} {c : Fin k} {w : ℂ}
    (h : rowOp ℂ z c c P = w • P) {s : σ →₀ ℕ} (hs : s ∈ P.support) :
    ((∑ i, s (z (c, i)) : ℕ) : ℂ) = w := by
  have := congrArg (coeff s) h
  rw [rowOp_apply, coeff_sum, coeff_smul] at this
  simp only [coeff_X_mul_pderiv, ← Finset.sum_mul, smul_eq_mul] at this
  have h2 := mul_right_cancel₀ (mem_support_iff.1 hs) this
  exact_mod_cast h2
end GlobalTheory.CompactHarm
