-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.rowGen_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:28.552191+00:00
-- url     : https://prove2.me/submissions/3e5764b8-680b-4f68-84fa-45b41898b281

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_ae.hex_f4.Thm_Formalism_CohomologicalDescent_LR_der_X
import Theorems.hex_48.hex_aa.Thm_P2M_Formalism_CohomologicalDescent_LR_rowGen_X__8e72c4fe10ca
import Theorems.hex_a6.hex_43.Thm_P2M_Formalism_CohomologicalDescent_LR_rowGen_C__a5547506aa1f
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
theorem _root_.solution {r n : ℕ} (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    (1 + if a = b then Polynomial.X else 0) * Polynomial.derivative (rowGen ℚ a b f) =
      rowGen ℚ a b (der r n a b f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [rowGen_C', ← MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, mul_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      ← hp, der_X, rowGen_X']
    by_cases h1 : v.1 = b
    · by_cases h2 : a = b
      · subst h2
        have e : ((a, v.2) : Fin r × Fin n) = v := by rw [← h1]
        simp only [h1, if_true, rowGen_X', e]
        simp
        ring
      · have h3 : ¬ ((a, v.2) : Fin r × Fin n).1 = b := h2
        simp only [h1, h2, if_true, if_false, rowGen_X', h3]
        simp
        ring
    · simp only [h1, if_false, map_zero]
      simp
      ring
end Formalism.CohomologicalDescent.LR
