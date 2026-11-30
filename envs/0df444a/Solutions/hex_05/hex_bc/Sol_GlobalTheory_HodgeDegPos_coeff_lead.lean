-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.coeff_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:10.852472+00:00
-- url     : https://prove2.me/submissions/f77a88db-27e4-4046-b336-525e7aee2bd7

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft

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
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution {S κ : Type} [Finite S] [LinearOrder S] (T : Finset κ) (u v : κ → S)
    (h : ∀ p ∈ T, u p < v p) :
    (∏ p ∈ T, (X (u p) - X (v p) : MvPolynomial S ℝ)).coeff (∑ p ∈ T, Finsupp.single (u p) 1) = 1 := by
  let m : MonomialOrder S := MonomialOrder.lex
  have hlt : ∀ p ∈ T, m.toSyn (m.degree (X (v p) : MvPolynomial S ℝ)) <
      m.toSyn (m.degree (X (u p) : MvPolynomial S ℝ)) := by
    intro p hp
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
    refine MonomialOrder.lex_lt_iff.mpr ?_
    exact Finsupp.Lex.single_strictAnti (h p hp)
  have hmon : ∀ p ∈ T, m.Monic (X (u p) - X (v p) : MvPolynomial S ℝ) := by
    intro p hp
    unfold MonomialOrder.Monic
    rw [MonomialOrder.leadingCoeff_sub_of_lt (hlt p hp), MonomialOrder.leadingCoeff_X]
  have h1 := (MonomialOrder.Monic.prod hmon).coeff_degree
  rw [MonomialOrder.degree_prod (fun p hp => (hmon p hp).ne_zero)] at h1
  rw [← h1]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [MonomialOrder.degree_sub_of_lt (hlt p hp), MonomialOrder.degree_X]
end GlobalTheory.HodgeDegPos
