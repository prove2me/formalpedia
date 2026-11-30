-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.rename_swapAt_invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:33.923155+00:00
-- url     : https://prove2.me/submissions/21e0deb1-b006-494a-adda-19b865397f9c

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_14.hex_e1.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_sum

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
theorem _root_.solution (j : ℕ) (al be : ι → ℝ) (τ : ι) (a b : Fin N)
    (h1 : (b : ℕ) = a + 1) (h2 : (b : ℕ) ≠ j) :
    rename (swapAt τ a b) (invForm (N := N) j al be) = invForm j al be := by
  unfold invForm pLow pHigh
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_add, map_mul, map_mul, rename_C, rename_C,
    rename_swapAt_sum τ t a b (fun i : Fin N => (i : ℕ) < j) (by omega),
    rename_swapAt_sum τ t a b (fun i : Fin N => j ≤ (i : ℕ)) (by omega)]
end GlobalTheory.FlagPoly.DiscLin
