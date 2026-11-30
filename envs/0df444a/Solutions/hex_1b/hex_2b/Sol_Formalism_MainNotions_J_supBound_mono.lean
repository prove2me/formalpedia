-- Prove2me | solution 1 for Formalism.MainNotions.J.supBound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:34.776113+00:00
-- url     : https://prove2.me/submissions/5346feb4-a257-432d-b8d0-49a4313a6ebb

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_a8.hex_86.Thm_Formalism_MainNotions_J_scale_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {X : DivX D} {Lc : placeRankTwoOne.Loc D X} {C C' : ℝ}
    (h : placeRankTwoOne.ThetaSupBound D large₂ X Lc C) (hC : C ≤ C') : placeRankTwoOne.ThetaSupBound D large₂ X Lc C' := by
  intro u i L L' hi
  have hL := (scale_pos large₂.sc).2.1
  have h0 : (0 : ℝ) ≤ (D.R.f : ℝ) * placeRankTwoOne.NN D ^ 2 * large₂.sc.L :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hL.le
  have h1 := mul_le_mul_of_nonneg_right hC h0
  have h2 := h u i L L' hi
  linarith
end Formalism.MainNotions.J
