-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Tri.log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:36:41.095348+00:00
-- url     : https://prove2.me/submissions/3ab960c1-c7f9-41bc-b8f1-969302bbff09

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Theorems.hex_06.hex_81.Thm_PositivityTheory_ThKEnd_Grp_Tri_neg
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}
namespace PositivityTheory.ThKEnd.Grp
namespace Tri
theorem _root_.solution {x : Matrix n n R} (hx : Tri e f x) :
    Tri e f (x - (⅟2 : A) • (x * x)) ∧ (x - (⅟2 : A) • (x * x)) * f = x * f := by
  refine ⟨?_, by rw [Matrix.sub_mul, Matrix.smul_mul, hx.mf hx, smul_zero, sub_zero]⟩
  rw [sub_eq_add_neg]
  exact hx.add ((hx.mul hx).smul _).neg
end Tri
end PositivityTheory.ThKEnd.Grp
