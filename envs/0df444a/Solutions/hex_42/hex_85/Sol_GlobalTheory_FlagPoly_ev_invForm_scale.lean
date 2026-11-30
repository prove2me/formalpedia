-- Prove2me | solution 1 for GlobalTheory.FlagPoly.ev_invForm_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:49.258655+00:00
-- url     : https://prove2.me/submissions/0c70b244-a887-4c77-8cc3-2d6051e679d1

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_7d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariantStatement
import Definitions.hex_f3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminantStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultiple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (j : ℕ) (al be : ι → ℝ) (k : ℝ)
    (lam : ι → Fin N → ℝ) :
    ev lam (invForm j (fun τ => k * al τ) (fun τ => k * be τ)) = k * ev lam (invForm j al be) := by
  simp only [ev, invForm, map_sum, map_add, map_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring
end GlobalTheory.FlagPoly
