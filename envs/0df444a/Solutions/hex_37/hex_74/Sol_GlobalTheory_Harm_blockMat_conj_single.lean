-- Prove2me | solution 1 for GlobalTheory.Harm.blockMat_conj_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:24:39.731503+00:00
-- url     : https://prove2.me/submissions/2c81029f-8016-402c-a757-59e7949b216f

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution {k l : κ} (hkl : k ≠ l) (c s s' : ℂ) :
    blockMat k l c s s' * single k k 1 * star (blockMat k l c s s') =
      (c * star c) • single k k 1 + (c * star s) • single k l 1 + (s * star c) • single l k 1 +
        (s * star s) • single l l 1 := by
  simp only [smul_single, smul_eq_mul, mul_one]
  simp only [blockMat, star_eq_conjTranspose, conjTranspose_add, conjTranspose_one,
    conjTranspose_single, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hkl, single_mul_single_of_ne _ _ _ _ hkl.symm,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, single_apply]
  by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    simp_all [eq_comm] <;> ring
end GlobalTheory.Harm
