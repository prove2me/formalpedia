-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:29.925467+00:00
-- url     : https://prove2.me/submissions/4b0ef569-2c43-4d3a-bbf2-adb5154d6acd

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_77.hex_34.Thm_Formalism_DegreeFormula_PermutationPointDegree_sum_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution (N : ℕ) :
    (∑ a : Fin N, ∑ b : Fin N, if a < b then 1 else 0 : ℕ) = N * (N - 1) / 2 := by
  rw [← PermutationPointDegree.sum_delta N]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.card_filter, ← Fin.card_Ioi]
  congr 1; ext b; simp
end GlobalTheory.FlagPoly.DiscLin
