-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.degFl_eq_formDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:09.539943+00:00
-- url     : https://prove2.me/submissions/6a90a6fb-98cc-495a-b6e7-b93c5e57be90

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial
import Theorems.hex_7e.hex_aa.Thm_GlobalTheory_FlagFormDeg_coeff_aeval_lin
import Theorems.hex_37.hex_d2.Thm_GlobalTheory_FlagFormDeg_pderiv_rootForm
import Theorems.hex_be.hex_22.Thm_GlobalTheory_FlagFormDeg_constantCoeff_rootForm
import Theorems.hex_b0.hex_96.Thm_GlobalTheory_FlagFormDeg_volExp_eq
import Theorems.hex_df.hex_90.Thm_GlobalTheory_FlagFormDeg_prod_pairs
import Theorems.hex_e2.hex_c8.Thm_GlobalTheory_FlagFormDeg_factorial_permExp
import Theorems.hex_88.hex_7b.Thm_GlobalTheory_FlagFormDeg_superFact_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (P : Pol ι N) :
    degFl ι N P = formDeg (toForm P) := by
  rw [formDeg, toForm, volExp_eq, coeff_aeval_lin rootForm inc pderiv_rootForm constantCoeff_rootForm, prod_pairs,
    C_mul', map_smul, map_sum, eq_div_iff (pow_ne_zero _ (superFact_ne_zero N)), degFl, smul_eq_mul, mul_assoc,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [apolar_monomial, factorial_permExp]
  ring
end GlobalTheory.FlagFormDeg
