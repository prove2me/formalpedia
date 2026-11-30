-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.pderiv_aeval_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:49.990566+00:00
-- url     : https://prove2.me/submissions/184c9e14-2de3-4ec9-8dcc-3a2a790fa0eb

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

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
omit [Fintype E]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (r : V → MvPolynomial E ℝ) (e : E) (c : V → ℝ) (h : ∀ x, pderiv e (r x) = C (c x))
    (P : MvPolynomial V ℝ) :
    pderiv e (aeval r P) = aeval r (∑ x, C (c x) * pderiv x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p y hp =>
    have : ∑ x, C (c x) * pderiv x (p * X y) = (∑ x, C (c x) * pderiv x p) * X y + p * C (c y) := by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X,
        Pi.single_apply]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [mul_comm]
    rw [this, map_mul, Derivation.leibniz, hp, aeval_X, h, map_add, map_mul, map_mul, aeval_X, aeval_C]
    simp only [smul_eq_mul, algebraMap_eq]
    ring
end GlobalTheory.FlagFormDeg
