-- Prove2me | solution 1 for GlobalTheory.LinkRel.VV_ext_pref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:16:17.462136+00:00
-- url     : https://prove2.me/submissions/118e53b8-40ed-4ec6-a70f-d71c6b56fba3

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_LinkRel_exists_pref
import Theorems.hex_bd.hex_f2.Thm_GlobalTheory_FrameBiextId_ps_ext
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinkRel
variable {V : Type} [CommRing V]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {t : SAB H (Sp V)} {d : ℕ}
  {xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {j : t.PP.L.ι}
namespace GlobalTheory.LinkRel
theorem _root_.solution (j : t.PP.L.ι) {n : ℕ} {f g : PS V n d}
    (h : ∀ m (y : (jOG (𝟙 (Sp V)) d m n).left) J, Pref t.PP.L j y J → VV m y f = VV m y g) : f = g :=
  ps_ext fun m => cst_ext fun y => by
    obtain ⟨J, hJ⟩ := exists_pref t.PP.L j t.PP.isLB (Z := (jOG (𝟙 (Sp V)) d m n).left) y
    exact h m y J hJ
end GlobalTheory.LinkRel
