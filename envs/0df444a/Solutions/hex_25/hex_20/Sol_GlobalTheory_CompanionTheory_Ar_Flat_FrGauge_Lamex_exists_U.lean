-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.exists_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:12.476951+00:00
-- url     : https://prove2.me/submissions/a04931c7-fdd9-4e16-85ef-08d6c18b2d37

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_fibPt_fst
import Theorems.hex_dd.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_exists_unit__560add59ebbf
import Theorems.hex_3b.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_cube_eq
import Theorems.hex_ff.hex_00.Thm_GlobalTheory_T_generator_ratio_unit_exists
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FrRatio
open ReciprocityTheory.ChartRestriction.G.DVR (pullGen_isGen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {k : Type} [Field k] {x : Sp k ⟶ X} {Q : AbQuot t x} {d d' : ℕ}
  (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d')
  (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)) (Qs : Fin d' → PS k 1 d)
variable {g gB Qs}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
theorem _root_.solution (hw : w.IsGen) (hq : ∀ m, fibPt t x (g.x m) ≫ Q.q = homAt (𝟙 (Sp k)) (sub1 Qs m) ≫ gB.x m) (m : ℕ) :
    ∃ U : (Jet k (Fin 2 × Fin d) m)ˣ, TrG g gB w Qs m (unitΓ U⁻¹) := by
  obtain ⟨u, hu⟩ := GlobalTheory.T.generator_ratio_unit_exists t.G.left Q.tB.G.left (GF t x).left t.PP.L Q.tB.PP.L (pullback.fst t.G.hom x) Q.q.left
    t.PP.isLB Q.tB.PP.isLB w hw (Sp (Jet k (Fin 2 × Fin d) m)) (ULift (Finset (Fin 2))) (cubeF t x (xsG g m))
    (cφG t (xsG g m)) (phiM gB Qs m) (cε 2) (g.e m) (bG gB Qs m) (fun I => fibPt_fst t x _) (cube_eq hq m)
    (g.frame.gen m) (pullGen_isGen _ _ _ _ (gB.frame.gen m) _)
  obtain ⟨U, rfl⟩ := exists_unitΓ _ u
  exact ⟨U, hu⟩
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
