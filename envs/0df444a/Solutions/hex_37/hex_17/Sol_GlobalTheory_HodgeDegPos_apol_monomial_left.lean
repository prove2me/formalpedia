-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.apol_monomial_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:07:00.091335+00:00
-- url     : https://prove2.me/submissions/ced537b2-a33b-4ed8-947b-3c9cd592f617

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_0f.hex_2c.Thm_GlobalTheory_HodgeDegPos_apol_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (Q : MvPolynomial S ℝ) (m : S →₀ ℕ) (c : ℝ) :
    apol (monomial m c) Q = c * (facM m * Q.coeff m) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [apol_monomial, coeff_monomial, coeff_monomial]
    by_cases h : m = u
    · subst h; simp; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  | add p q hp hq => rw [map_add, hp, hq, coeff_add]; ring
end GlobalTheory.HodgeDegPos
