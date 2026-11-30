-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.lift_sqMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:36.485756+00:00
-- url     : https://prove2.me/submissions/78b147d2-67c0-4414-b9b1-718de579f9d9

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {B B' : Scheme.{0}} {t : SAB H B} {t' : SAB H B'} {f : B' ⟶ B} (mp : SABMap t' t f)
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution {T' : Over B'} {T : Over B} (g : T'.left ⟶ T.left) (p' q' : T' ⟶ t'.G) (p q : T ⟶ t.G)
    (hp : p'.left ≫ mp.φ = g ≫ p.left) (hq : q'.left ≫ mp.φ = g ≫ q.left) :
    (lift p' q').left ≫ (sqMap mp).left = g ≫ (lift p q).left := by
  apply pullback.hom_ext
  · show (_ ≫ (sqMap mp).left) ≫ (fst t.G t.G).left = (_ ≫ _) ≫ (fst t.G t.G).left
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_fst, sqMap, lift_fst, ← hp]
    show (lift p' q').left ≫ (fst t'.G t'.G).left ≫ mp.φ = _
    rw [← Category.assoc, ← Over.comp_left, lift_fst]
  · show (_ ≫ (sqMap mp).left) ≫ (snd t.G t.G).left = (_ ≫ _) ≫ (snd t.G t.G).left
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_snd, sqMap, lift_snd, ← hq]
    show (lift p' q').left ≫ (snd t'.G t'.G).left ≫ mp.φ = _
    rw [← Category.assoc, ← Over.comp_left, lift_snd]
end GlobalTheory.FrameAdjUp
