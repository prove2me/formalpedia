-- Prove2me | solution 1 for GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:22.360049+00:00
-- url     : https://prove2.me/submissions/682fccf0-e778-487b-9dc1-c8e82101bb74

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivative
import Theorems.hex_c3.hex_5b.Thm_GlobalTheory_BKReal_coeff_iterate_derivative_descFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open GlobalTheory GlobalTheory.BKReal
namespace GlobalTheory.BKReal
theorem _root_.solution :
    ∀ (K : Type) [NormedField K] (p : ℕ) (f : K⟦X⟧), descN K p f = X ^ p * (⇑(derivative K))^[p] f := by
  intro K _ p f
  ext n
  rw [coeff_descN, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_iterate_derivative_descFactorial, Nat.sub_add_cancel h]
  · rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero, zero_mul]
end GlobalTheory.BKReal
