-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.PP_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:44:53.634103+00:00
-- url     : https://prove2.me/submissions/cde3f128-1e27-4b06-ba00-b39b89696783

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_59.hex_5e.Thm_PositivityTheory_Xgn_GermSystem_aug_jQ
import Theorems.hex_88.hex_68.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_jQ_X
import Theorems.hex_b5.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ps_ext
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3b.hex_3f.Thm_PositivityTheory_HtPt_Cd_coord_aug
import Theorems.hex_ec.hex_e0.Thm_PositivityTheory_HtPt_Cd_ker_aug_pow
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d n : ℕ}
variable (g g₂ : GermAt t x d)
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution {u v : Q S d n} (h : ∀ m, PP m g.x u = PP m g.x v) : u = v := by
  refine Subtype.ext (funext fun i => ps_ext fun m => ?_)
  have := (coord_aug g (jetAug : Jet S (Fin n × Fin d) m →ₐ[S] S) (ker_aug_pow _ m) (PP m g.x u) (by
    rw [PP, ← Category.assoc, homAt_comp, aug_jQ, g.chart.zero])).unique ⟨aug_jQ m ![u], rfl⟩ ⟨aug_jQ m ![v], h m⟩
  have e := AlgHom.congr_fun this (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), i)))
  rwa [jQ_X, jQ_X] at e
end PositivityTheory.Xgn.GermSystem
