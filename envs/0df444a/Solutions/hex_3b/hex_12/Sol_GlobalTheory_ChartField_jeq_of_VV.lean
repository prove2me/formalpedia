-- Prove2me | solution 1 for GlobalTheory.ChartField.jeq_of_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:14:24.377256+00:00
-- url     : https://prove2.me/submissions/00bc3e9c-8939-4faa-8266-b5cd3b8de412

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_b4.hex_90.Thm_GlobalTheory_RatioPh1_jeq_of_psJet
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.ChartField
variable {S : Type} [CommRing S] {d : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {x0 : Sp S ⟶ X0} {x x' : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.ChartField
theorem _root_.solution (t : SAB H X0) (x0 : Sp S ⟶ X0) {m n : ℕ} {f g : PS S n d}
    (h : ∀ (y : (jOG x0 d m n).left) J, Good t.PP.L y J → VV m y f = VV m y g) : JEq m f g :=
  RatioPh1.jeq_of_psJet (cst_ext fun y => by
    choose J hJ using fun ψ : (jOG x0 d m n).left ⟶ t.G.left => exists_chart t.PP.isLB (ψ y)
    exact h y J hJ)
end GlobalTheory.ChartField
