-- Prove2me | solution 1 for GlobalTheory.FlagAnti.formDeg_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:15.932822+00:00
-- url     : https://prove2.me/submissions/a40d10d1-35b4-4431-825d-e56bac8ab51c

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_FlagAnti_weight_volExp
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
theorem solution {ω : FormPol ι N} {k : ℕ} (hω : ω.IsHomogeneous k) (hk : k ≠ dimFl ι N) :
    formDeg ω = 0 := by
  have hv : Finsupp.degree (volExp : (ι × Fin N × Fin N) →₀ ℕ) = dimFl ι N := by
    rw [Finsupp.degree_eq_weight_one]; exact weight_volExp
  rw [formDeg, hω.coeff_eq_zero (fun h => hk (h.symm.trans hv)), zero_div]
