-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.rename_swapAt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:17.114789+00:00
-- url     : https://prove2.me/submissions/c8acf0ca-157b-468b-872f-eb52b1423bd3

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant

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
theorem _root_.solution (τ t : ι) (a b : Fin N) (p : Fin N → Prop) [DecidablePred p]
    (hp : p a ↔ p b) :
    rename (swapAt τ a b) (∑ i ∈ Finset.univ.filter p, (X (t, i) : Pol ι N) ^ 1) =
      ∑ i ∈ Finset.univ.filter p, (X (t, i) : Pol ι N) ^ 1 := by
  simp only [map_sum, pow_one, rename_X, swapAt]
  by_cases ht : t = τ
  · simp only [ht, if_true]
    refine Finset.sum_equiv (Equiv.swap a b) (fun i => ?_) (fun i _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : i = a
    · subst h1; simpa using hp
    · by_cases h2 : i = b
      · subst h2; simpa using hp.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [ht]
end GlobalTheory.FlagPoly.DiscLin
