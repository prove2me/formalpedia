-- Prove2me | solution 1 for GlobalTheory.RunJoin.NoPoint.subsingleton_sections_of_no_leadingTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:33.866795+00:00
-- url     : https://prove2.me/submissions/0899e30f-3bd8-47e5-8f0d-9491160f6409

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_2d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonSectionsOfNoLeadingTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.NoPoint
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace GlobalTheory.RunJoin.NoPoint
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (hd : G.del = 0) (la : HeightOneSpectrum (𝓞 B.KO))
    (hB : InBasis G la) : Subsingleton (SectionSheafQuotient X la G.w wF) := by
  haveI : IsEmpty (Fin G.del) := by rw [hd]; infer_instance
  have h := hB.2
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  exact (Submodule.subsingleton_iff (Kp X la G.N)).1 (subsingleton_of_bot_eq_top h)
end GlobalTheory.RunJoin.NoPoint
