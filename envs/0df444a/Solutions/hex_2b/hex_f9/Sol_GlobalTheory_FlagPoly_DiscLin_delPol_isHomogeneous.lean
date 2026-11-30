-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.delPol_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:32.27363+00:00
-- url     : https://prove2.me/submissions/e19bca5e-be09-49ec-a9a5-dee4cd23bf06

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_2b.hex_79.Thm_GlobalTheory_FlagPoly_DiscLin_sum_pairs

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
theorem _root_.solution : (delPol ι N).IsHomogeneous (dimFl ι N) := by
  have h : dimFl ι N = ∑ _τ : ι, ∑ a : Fin N, ∑ b : Fin N, if a < b then 1 else 0 := by
    rw [sum_pairs]; simp [dimFl]
  rw [h]
  unfold delPol
  refine IsHomogeneous.prod _ _ _ fun t _ => IsHomogeneous.prod _ _ _ fun a _ =>
    IsHomogeneous.prod _ _ _ fun b _ => ?_
  split_ifs
  · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  · exact isHomogeneous_one _ _
end GlobalTheory.FlagPoly.DiscLin
