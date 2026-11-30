-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Cd_val__eq_d4f2fbb43e61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:23.561689+00:00
-- url     : https://prove2.me/submissions/bc264b26-c906-427a-92cc-f146a5ed7bf2

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_1b.hex_b9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ActGeneratorZero
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_f4.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_pow
import Theorems.hex_ab.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_0
import Theorems.hex_a6.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_2
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d n : ℕ}
variable (g g₂ : GermAt t x d)
variable {g g₂} {φ : Q S d 1} (hφ : ∀ m, g₂.x m = PP m g.x φ)
include hφ
omit hφ
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution (hp : PowFns t) {K : Type} [Fintype K] {ξ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
    {w w' : LB.Gen (LB.LinComb t.PP.L ξ ε)} (hw : w.IsGen) (hw' : w'.IsGen) {T : Over X0} {z : T.left} {J}
    (hJ : Good t.PP.L z J) (h : val₂ w z J (1 : T ⟶ t.G) 1 = 1) (h' : val₂ w' z J (1 : T ⟶ t.G) 1 = 1)
    (p q : T ⟶ t.G) : val₂ w z J p q = val₂ w' z J p q := by
  have key := ratio_pow (hp 3).2 t.PP.isLB (fun U _ h => rfl)
    (pullGen_isGen _ _ _ _ hw (lift (powPr t.G (0 : Fin 3)) (powPr t.G (2 : Fin 3))).left)
    (pullGen_isGen _ _ _ _ hw' (lift (powPr t.G (0 : Fin 3)) (powPr t.G (2 : Fin 3))).left) p p q hJ
  simpa only [val_ros _ _ hJ, tup_0, tup_2, h, h', _root_.mul_one] using key
end PositivityTheory.HtPt.Cd
