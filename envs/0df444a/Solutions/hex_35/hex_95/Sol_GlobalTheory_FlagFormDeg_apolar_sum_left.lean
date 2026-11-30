-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.apolar_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:14:14.016563+00:00
-- url     : https://prove2.me/submissions/0512e88b-7289-4575-8396-c1680de0d340

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial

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
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
omit [DecidableEq V]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution {α : Type} (s : Finset α) (c : α → ℝ) (F : α → MvPolynomial V ℝ) (Q : MvPolynomial V ℝ) :
    apolar (∑ a ∈ s, C (c a) * F a) Q = ∑ a ∈ s, c a * apolar (F a) Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [apolar_monomial, coeff_sum, coeff_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
end GlobalTheory.FlagFormDeg
