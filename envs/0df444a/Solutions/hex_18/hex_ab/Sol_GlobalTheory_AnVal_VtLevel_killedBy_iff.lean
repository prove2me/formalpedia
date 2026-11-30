-- Prove2me | solution 1 for GlobalTheory.AnVal.VtLevel.killedBy_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:02:39.707768+00:00
-- url     : https://prove2.me/submissions/8ae2b38a-d528-48ec-be73-b912b56f73dd

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FockLaws
import Definitions.hex_42.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppellHumbertFrameSemicharacter
import Definitions.hex_0f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SectionReadingExistsUniqueIsTheta
import Definitions.hex_7e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExpNsmulEqPowVt
import Definitions.hex_4e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalfIntegralGeneratorTraceEqOne
import Definitions.hex_58.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SectionAtLevelPointEqTranslateByRepresentative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnVal GlobalTheory.AnVal.VtLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] {y : FrPt Xo c ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {el : Fin g ≃ Lt1 Dw} (Φ : AnPt y g ty el)
namespace GlobalTheory.AnVal.VtLevel
theorem _root_.solution (I : Ideal (𝓞 E)) (z : Fin g → ℂ) :
    KilledBy Xo I (Φ.e z) ↔ ∀ α ∈ I, tyAct ty α z ∈ Φ.lat := by
  refine forall₂_congr fun α _ => ?_
  rw [← Φ.lin, Φ.e_ker]
end GlobalTheory.AnVal.VtLevel
