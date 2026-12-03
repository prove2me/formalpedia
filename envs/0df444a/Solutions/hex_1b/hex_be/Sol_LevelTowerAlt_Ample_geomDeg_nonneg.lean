-- Prove2me | solution 1 for LevelTowerAlt.Ample.geomDeg_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:41:50.645722+00:00
-- url     : https://prove2.me/submissions/08e8777e-5036-4748-a9bb-11fe56a5000e

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
import Definitions.hex_1f.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSheetHessPSD
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_51.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreAssembly
import Definitions.hex_30.hex_29.Def_Development_WeilBound_CoreStatements_FlagImmersions_ArithmeticIntersectionDivisorSupport
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_5a.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionDivisorSupportStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_98.hex_08.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AmpleGenericFibreOfCombination
import Theorems.hex_df.hex_d8.Thm_LevelTowerAlt_Ample_coneTangent
import Theorems.hex_09.hex_0d.Thm_LevelTowerAlt_Ample_maDensity_one
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_f9.hex_42.Thm_P2M_GroundTheory_Heights__Heights_Inter_analyticAt_of_eventually_differentiableAt_1dd9a6cb1b42
import Theorems.hex_e2.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isOpen_multicone_ce8187823631
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ad.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Ample
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt.Ample
theorem _root_.solution {P W : Ideal (MRing J)} {N : HermLine J} (hN : IsSemipositiveH P N) (hW : P ≤ W) :
    0 ≤ geomDeg W N 1 := by
  classical
  unfold geomDeg ptsIntegral
  split_ifs with hΨ
  · refine MeasureTheory.integral_nonneg fun y => finsum_nonneg fun w => finsum_nonneg fun _ => ?_
    unfold sheetDensity
    split_ifs with hg
    · have hev := hg.choose_spec.2
      set gm := hg.choose
      have hP : ∀ᶠ y' in 𝓝 y, gm y' ∈ mcPts P := hev.mono fun y' h => ⟨h.2.1.1, fun f hf => h.2.1.2 f (hW hf)⟩
      have hz := hP.self_of_nhds
      have han : AnalyticAt ℂ gm y :=
        GroundTheory.Heights₂.Heights.Inter.analyticAt_of_eventually_differentiableAt (hev.mono fun _ h => h.1)
      have hlog : ContDiffAt ℝ 2 (fun z => Real.log (N.h z)) (gm y) :=
        ((hN.1.contDiffAt (StokesStep.isOpen_multicone.mem_nhds hz.1)).of_le
          (WithTop.coe_le_coe.2 le_top)).log (N.pos _ hz.1).ne'
      have h1 := ReciprocityTheory.AnForm.levi_comp (Pi.single 0 1) han hlog
      have h2 := hN.2 _ hz _ (coneTangent han.differentiableAt hP (Pi.single 0 1))
      have h3 := maDensity_one ((fun z => Real.log (N.h z)) ∘ gm) y
      rw [h1] at h3
      rw [_root_.one_mul]
      exact le_of_le_of_eq (mul_nonneg (by positivity) h2) h3.symm
    · exact le_rfl
  · exact le_rfl
end LevelTowerAlt.Ample
