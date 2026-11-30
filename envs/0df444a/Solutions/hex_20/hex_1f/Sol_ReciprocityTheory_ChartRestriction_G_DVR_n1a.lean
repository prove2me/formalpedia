-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.n1a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:33.899189+00:00
-- url     : https://prove2.me/submissions/711eb643-7a9f-4f14-839e-537ae6933312

import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_q_shift
import Theorems.hex_73.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_fe_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution : ValuationMinRepresentatives := by
  intro V _ _ _ ϖ hϖ D Q hQ F _ _ v hv k hk S hS s r
  refine ⟨fun h α _ => h α, fun h χ => ?_⟩
  obtain ⟨α, hα, m0, rfl⟩ := hS χ
  have H := SectionScalarValuation.fe_move hϖ hQ hv k m0 α s (h α hα)
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : r + (Q α : ℚ) / k + ((k * Q m0 + bOf D.toPre Q m0 α : ℤ) : ℚ) = r + (Q (α + k • m0) : ℚ) / k := by
    rw [q_shift hϖ hQ α m0 k]; push_cast; field_simp; ring
  rwa [e] at H
end ReciprocityTheory.ChartRestriction.G.DVR
