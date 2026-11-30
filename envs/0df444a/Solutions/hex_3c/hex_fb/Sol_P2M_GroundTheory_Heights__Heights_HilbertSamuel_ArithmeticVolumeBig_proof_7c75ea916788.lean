-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBig_proof_7c75ea916788
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:41:07.650943+00:00
-- url     : https://prove2.me/submissions/0e9e5b48-01ae-4070-b603-2804fe8d476a

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_f1.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharZeroOfIsHorizontal
import Theorems.hex_a0.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_charZero_of_isHorizontal_8135103e5e8a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithmeticVolumeBig
theorem _root_.solution (hB : G6.StatementB) (hZ : ArithmeticVolumeDegreeZero.Statement) : ArithmeticVolumeBig.Statement := by
  intro K _ ι _ Ω _ y D A P0 II hD hII har hb hP0 hs hnef hc
  by_cases hbig : 0 < genDeg (mCoordIdeal y) D A.a
  · have : CharZero Ω := charZero_of_isHorizontal y har.2.2.1
    exact hB K ι Ω y D A P0 II hD hII har hb ⟨hP0, hs, hc, hnef, hbig⟩
  · exact hZ K ι Ω y D A P0 II hD hII har hb hP0 hs hnef hc (not_lt.mp hbig)
end ArithmeticVolumeBig
end GroundTheory.Heights₂.Heights.HilbertSamuel
