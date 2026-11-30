-- Prove2me | solution 1 for GlobalTheory.ChainRule.sval_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:28:46.298843+00:00
-- url     : https://prove2.me/submissions/f3441fee-0a73-4f35-a7b9-1cebed51a516

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
import Theorems.hex_70.hex_2e.Thm_GlobalTheory_ChainRule_sval_valueAt
import Theorems.hex_07.hex_0d.Thm_GlobalTheory_ChainRule_sval_pullSec
import Theorems.hex_e6.hex_40.Thm_GlobalTheory_ChainRule_jetSubstActionPoints_single_comp_chart_coordinate
import Theorems.hex_f0.hex_3b.Thm_GlobalTheory_ChainRule_gs_sg
import Theorems.hex_74.hex_1b.Thm_GlobalTheory_ChainRule_val_eL
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ChainRule
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S} (C : ChartAt Xo c y) (m : ℕ)
variable {m} {z : (jO y C.d m 1).left}
variable {J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι}
variable (hJ : Good Xo.univ.t.PP.L z J)
include hJ
namespace GlobalTheory.ChainRule
theorem _root_.solution {k : ℕ} {F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (ptO Xo y.x))} {f : PS S 1 C.d}
    (hf : IsGerm y C.d C.x C.B.A.act C.e C.wP k F f) (a : 𝓞 E) :
    sval (L := Xo.univ.t.PP.L) (φ := fun _ : Fin 1 => (snd (ptO Xo y.x) Xo.univ.t.G).left) (ε := fun _ => (k : ℤ)) F
      (lift (jBase y C.d m 1) (px C m a)).left z J =
      jv C m z (ev ![C.B.A.act a] f) * ((val C.wP (px C m a).left z J * ea C z J a (H.w0 * a)) ^ k).val := by
  obtain ⟨F', τ, hP, hC, hV⟩ := hf m
  have v₁ := sval_valueAt hV (sg C m ![a]).left hJ
  have v₂ : val τ (sg C m ![a]).left z J = val (eL y C.d C.x C.B.A.act C.e C.wP m) (sg C m ![a]).left z J ^ k :=
    (val_corr hJ hC _).trans (map_pow _ _ _)
  have e₁ : sg C m ![a] ≫ jBase y C.d m 1 = jBase y C.d m 1 := Over.OverMorphism.ext (spMap_comp_alg _)
  have e : (fun i => C.B.A.act (![a] i)) = ![C.B.A.act a] := by
    funext i; fin_cases i; rfl
  rw [sval_pullSec hP _ hJ, ← Over.comp_left, ← Over.comp_left, ptSecT, comp_lift, lift_whiskerRight, Category.comp_id,
    e₁, jetSubstActionPoints_single_comp_chart_coordinate, v₂, val_eL C hJ, gs_sg, e] at v₁
  exact v₁
end GlobalTheory.ChainRule
