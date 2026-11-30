-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.jr_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:29.718232+00:00
-- url     : https://prove2.me/submissions/c44704b7-6e87-4837-99e9-80fbed8ed47b

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_98.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_homAt_fib
import Theorems.hex_f8.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_sqPt
import Theorems.hex_b0.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_left_shift_second_point
import Theorems.hex_03.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_left_shift_first_point
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X) {d : ℕ} (xm : ∀ m, jOG x d m 1 ⟶ t.G)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
theorem _root_.solution {f : Fin d → PS k 1 d} {m : ℕ} {b : t.G ⟶ t.G} (h : xm m ≫ b = homAt x (sg1 f m) ≫ xm m)
    (I : Finset (Fin 2)) :
    jr t x xm m ≫ sqPt t x (psum t.G ![fst t.G t.G ≫ b, snd t.G t.G] I) =
      homAt (𝟙 (Sp k)) (sgL f m) ≫ fibPt t x (psum t.G ![jptG t x d xm m (0 : Fin 2), jptG t x d xm m (1 : Fin 2)] I) := by
  rw [jr_sqPt, homAt_fib]
  congr 1
  refine (psum_hom (preHom _) _ I).trans (Eq.trans ?_ (psum_hom (preHom _) _ I).symm)
  refine congrArg (fun z => psum t.G z I) (funext fun i => ?_)
  fin_cases i
  · exact (lift_fst_assoc _ _ _).trans (left_shift_first_point t x xm h).symm
  · exact (lift_snd _ _).trans (left_shift_second_point t x xm f m).symm
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
