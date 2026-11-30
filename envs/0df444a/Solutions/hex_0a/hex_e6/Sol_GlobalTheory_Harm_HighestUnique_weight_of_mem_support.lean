-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.weight_of_mem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:31.446744+00:00
-- url     : https://prove2.me/submissions/2c780b7f-f783-4657-95f9-f797a2df8b1d

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_b4.hex_8e.Thm_GlobalTheory_Harm_HighestUnique_coeff_X_mul_pderiv
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution (z : Fin p × Fin n → σ) (y : Fin q × Fin n → σ)
    {P : MvPolynomial σ K} {k : Fin n} {w : ℤ} (h : mixedOp K z y k k P = (w : K) • P)
    {m : σ →₀ ℕ} (hm : m ∈ P.support) :
    ∑ a, (m (z (a, k)) : ℤ) - ∑ b, (m (y (b, k)) : ℤ) = w := by
  have := congrArg (coeff m) h
  rw [mixedOp_apply, coeff_sub, coeff_sum, coeff_sum, coeff_smul] at this
  simp only [coeff_X_mul_pderiv, ← Finset.sum_mul, ← sub_mul, smul_eq_mul] at this
  have h2 := mul_right_cancel₀ (mem_support_iff.1 hm) this
  exact_mod_cast h2
end GlobalTheory.Harm.HighestUnique
