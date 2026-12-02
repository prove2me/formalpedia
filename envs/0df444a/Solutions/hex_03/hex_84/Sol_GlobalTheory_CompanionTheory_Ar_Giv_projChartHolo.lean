-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.projChartHolo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:29:57.050267+00:00
-- url     : https://prove2.me/submissions/42c44e24-c1f9-4595-a7ed-592ba5ef30e0

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_85.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicInverse
import Definitions.hex_02.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChart
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Theorems.hex_d3.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_projHoloLocal
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.NineStatements Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ProjChartHolo.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D M e he γ hγ hmem h0
  obtain ⟨W, hWo, hzW, F, hFd, hF⟩ := projHoloLocal II Ψ K ι Ω E D M e he (γ 0) hmem.self_of_nhds h0
  have hW : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ W := hγ.continuousAt.preimage_mem_nhds (hWo.mem_nhds hzW)
  obtain ⟨S, hS, hSp⟩ := (hγ.eventually_analyticAt.and hW).exists_mem
  have hFa : AnalyticAt ℂ (fun s => F (γ s)) 0 :=
    DifferentiableOn.analyticAt (fun t ht =>
      ((hFd.differentiableAt (hWo.mem_nhds (hSp t ht).2)).comp t
        (hSp t ht).1.differentiableAt).differentiableWithinAt) hS
  refine hFa.congr ?_
  filter_upwards [hW, hmem] with s h1 h2
  exact (hF (γ s) ⟨h1, h2⟩).2.symm
end GlobalTheory.CompanionTheory.Ar.Giv
