-- Prove2me | solution 1 for GlobalTheory.T.meanLogSupNorm_lower_bound_of_coreLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:01:28.421201+00:00
-- url     : https://prove2.me/submissions/6ebdcea9-452b-458a-ad6c-fb17d63b8c46

import Mathlib
import Definitions.hex_79.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundOfCoreLaws
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_5e.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLam
import Definitions.hex_c6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundOfCoreLawsStatement
import Theorems.hex_a2.hex_e8.Thm_GlobalTheory_lamwAt_of_lawsCore


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.RunIn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (D : D7) (T : Core D) (h : LawsCore T), GamAt T → ∀ (large₂ : SizeData₂ D), (∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) → ∀ (j : ℕ) (w : WeightFamilies.Wt D j) (C A : ℝ), C0 ≤ C → 2 ≤ A → Formalism.MainNotions.Gaps.EtaleWeightGaps.LAMwAt large₂ (recB h) j w C A := by
  first | exact @GlobalTheory.lamwAt_of_lawsCore | exact GlobalTheory.lamwAt_of_lawsCore | (intros; apply GlobalTheory.lamwAt_of_lawsCore <;> assumption)
end _root_.GlobalTheory.T
