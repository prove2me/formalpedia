-- Prove2me | Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticBiextensionChartComplexPoint
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticBiextensionChartComplexPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:42:14.412152+00:00
-- url     : https://prove2.me/theorems/b75cf609-6f46-5241-aaf6-dc4fcbddd246
-- title:
--   Exists Analytic Biextension Chart Complex Point
-- statement:
--   Definitions and structural lemmas for Exists Analytic Biextension Chart Complex Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAnalyticBiextensionChartComplexPoint.lean

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_eb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameAdjointnessSeriesTrivialStatement
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameExponentialJetsIsChartStatement
import Definitions.hex_27.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticFrameJetPairIsAnEStatement
import Definitions.hex_83.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticLineBundleFrameEqAppellHumbertStatement
import Definitions.hex_18.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameExponentialImmersionAtOriginStatement
import Definitions.hex_5b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorJetReadingStatement
import Definitions.hex_9b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJetsStatement
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsValueAtJetPointCmFrameSectionStatement
import Definitions.hex_cc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameFirstPartialLawTrivialStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameSecondPartialLawTrivialStatement
import Definitions.hex_35.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNormalisedIsoReadingOneAnalyticFrameStatement
import Definitions.hex_2b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameSymmetryTrivialStatement
import Theorems.hex_03.hex_b3.Thm_GlobalTheory_T_analyticFrame_adjointness_series_trivial
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_T_analyticFrame_exponential_immersion_at_origin
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_T_analyticFrame_first_partial_law_trivial
import Theorems.hex_28.hex_14.Thm_GlobalTheory_T_analyticFrame_second_partial_law_trivial
import Theorems.hex_aa.hex_57.Thm_GlobalTheory_T_analyticFrame_symmetry_trivial
import Theorems.hex_d4.hex_b7.Thm_GlobalTheory_T_analytic_line_bundle_frame_eq_appellHumbert
import Theorems.hex_26.hex_3a.Thm_GlobalTheory_T_cmFrame_exponential_jets_isChart
import Theorems.hex_b4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anFB_canon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AnVal
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] [StarRing (𝓞 E)] {y : FrPt Xo c ℂ} {g : ℕ}
  {ty : Fin g → (E →+* ℂ)} {el : Fin g ≃ Lt1 Dw} (Φ : AnPt y g ty el)
theorem isFrame_of_isAnE (hst : ∀ a : 𝓞 E, star a = H.bar a) (e : ∀ m, FrTy y g Φ.jx m) (he : Φ.IsAnE e) :
    IsFrame y g Φ.jx (anFB ty).G.F (anFB ty).A.act (anFB ty).ph1 (anFB ty).ph2 (anFB ty).sy (anFB ty).ad e := by
  have hI := GlobalTheory.T.analyticFrame_exponential_immersion_at_origin E H Dw l Xo c y g ty el Φ
  exact ⟨fun m => (he m).1, GlobalTheory.T.analyticFrame_first_partial_law_trivial E H Dw l Xo c y g ty el Φ hI e he,
    GlobalTheory.T.analyticFrame_second_partial_law_trivial E H Dw l Xo c y g ty el Φ hI e he, GlobalTheory.T.analyticFrame_symmetry_trivial E H Dw l Xo c y g ty el Φ hI e he,
    GlobalTheory.T.analyticFrame_adjointness_series_trivial E H Dw l Xo c y g ty el Φ hI hst e he⟩
noncomputable def AnPt.chartOf (hst : ∀ a : 𝓞 E, star a = H.bar a) (e : ∀ m, FrTy y g Φ.jx m) (he : Φ.IsAnE e)
    (wP : PrimTy H Xo) (hw : IsPrim wP) : ChartAt Xo c y where
  d := g
  B := anFB ty
  uvec := anUvec el
  x := Φ.jx
  e := e
  wP := wP
  h := 0
  chart := GlobalTheory.T.cmFrame_exponential_jets_isChart E H Dw l Xo c y g ty el Φ
  frame := isFrame_of_isAnE Φ hst e he
  prim := hw
  gauge := anFB_canon ty
  rig0 := (GlobalTheory.T.analytic_line_bundle_frame_eq_appellHumbert E H Dw l Xo c y g ty el Φ (GlobalTheory.T.analyticFrame_exponential_immersion_at_origin E H Dw l Xo c y g ty el Φ) e wP he hw).2
end
end GlobalTheory.AnVal


