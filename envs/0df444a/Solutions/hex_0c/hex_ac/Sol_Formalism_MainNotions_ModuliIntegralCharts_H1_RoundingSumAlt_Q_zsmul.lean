-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.Q_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:42:13.632595+00:00
-- url     : https://prove2.me/submissions/86269b8b-41b5-4a18-8e96-52e732138177

import Definitions.hex_4d.hex_61.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FramedFamilyStatement
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum
import Theorems.hex_f0.hex_71.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RoundingSumAlt_bOf_zsmul_right
import Theorems.hex_66.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_neg
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}
private theorem bOf_self_lemma (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (x : D.toPre.X) :
    bOf D.toPre Q x x = 2 * Q x := by
  have h1 := bOf_zsmul_right hϖ hQ (-1) x x
  rw [neg_one_zsmul] at h1
  have h2 : bOf D.toPre Q x (-x) = Q (x + -x) - Q x - Q (-x) := rfl
  rw [show x + -x = (0 : D.toPre.X) by abel, Q_zero (hϖ := hϖ) (D := D) (Q := Q) (hQ := hQ), Q_neg (hϖ := hϖ) (D := D) (Q := Q) (hQ := hQ)] at h2
  linarith
end Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
theorem _root_.solution (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (a : ℤ) (b : D.toPre.X) :
    Q (a • b) = a ^ 2 * Q b := by
  have h1 := bOf_self_lemma hϖ hQ (a • b)
  have h2 := bOf_zsmul_right hϖ hQ a b (a • b)
  have h3 := bOf_zsmul_right hϖ hQ a b b
  have h4 := bOf_self_lemma hϖ hQ b
  rw [h3, h4] at h2
  nlinarith [h1, h2]
end Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
