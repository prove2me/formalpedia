-- Prove2me | solution 1 for GlobalTheory.FlagAnti.weight_volExp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:09.784126+00:00
-- url     : https://prove2.me/submissions/692ea707-e1d0-44f4-9bab-a98062eb2aac

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_13.hex_40.Thm_GlobalTheory_FlagAnti_sum_ite_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
theorem solution : Finsupp.weight 1 (volExp : (ι × Fin N × Fin N) →₀ ℕ) = dimFl ι N := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  have e (p : ι × Fin N × Fin N) : (volExp : (ι × Fin N × Fin N) →₀ ℕ) p = if p.2.1 < p.2.2 then 1 else 0 := rfl
  simp only [e, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sum_ite_lt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl
