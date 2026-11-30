-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.val_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:46:56.093469+00:00
-- url     : https://prove2.me/submissions/e799d25a-7078-4ec6-b70f-60998980cb75

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_25.hex_49.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_vAdd_mul__d8c64f300812

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) {a y0 : D.what₂.LL} {s v : ℝ}
    (ha : a = 0 ∨ ur D w s ≤ (vAdd (D.plEq w) a : ℝ)) (hy : y0 = 0 ∨ -ur D w v ≤ (vAdd (D.plEq w) y0 : ℝ)) :
    a * y0 = 0 ∨ ur D w (s - v) ≤ (vAdd (D.plEq w) (a * y0) : ℝ) := by
  rcases ha with ha | ha
  · exact Or.inl (by rw [ha, zero_mul])
  rcases hy with hy | hy
  · exact Or.inl (by rw [hy, mul_zero])
  by_cases ha0 : a = 0
  · exact Or.inl (by rw [ha0, zero_mul])
  by_cases hy0 : y0 = 0
  · exact Or.inl (by rw [hy0, mul_zero])
  right
  rw [vAdd_mul' _ ha0 hy0]
  push_cast
  unfold DV.ur at *
  rw [mul_sub]
  linarith
end Formalism.MainNotions.WeilJacquetShalikaLaw
