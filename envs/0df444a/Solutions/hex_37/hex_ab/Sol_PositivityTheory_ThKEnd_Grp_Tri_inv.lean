-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Tri.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:57:10.445968+00:00
-- url     : https://prove2.me/submissions/2f6277ec-87d6-4d32-9c3f-14c75496aa70

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Theorems.hex_5e.hex_a0.Thm_PositivityTheory_ThKEnd_Grp_Tri_three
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
theorem _root_.solution {x y : Matrix n n R} (hx : Tri e f (x - 1)) (h : y * x = 1) : Tri e f (y - 1) := by
  have h3 := hx.three hx hx
  have : y - 1 = -(x - 1) + (x - 1) * (x - 1) := by
    have h4 : x * (1 - (x - 1) + (x - 1) * (x - 1)) = 1 := by
      rw [show x * (1 - (x - 1) + (x - 1) * (x - 1)) = 1 + (x - 1) * (x - 1) * (x - 1) by noncomm_ring, h3, add_zero]
    have h5 : y = 1 - (x - 1) + (x - 1) * (x - 1) := by
      exact left_inv_eq_right_inv h h4
    rw [h5]; abel
  rw [this]
  exact hx.neg.add (hx.mul hx)
end Tri
end PositivityTheory.ThKEnd.Grp
