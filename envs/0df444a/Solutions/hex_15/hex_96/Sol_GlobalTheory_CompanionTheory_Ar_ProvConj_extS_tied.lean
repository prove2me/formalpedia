-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProvConj.extS_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:51:45.407166+00:00
-- url     : https://prove2.me/submissions/00ebbebd-1408-484b-808f-49b8e6ee97d5

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
import Definitions.hex_4a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwaki
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsRingHomComplex
import Theorems.hex_19.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_ext_phReg
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_ext_mid
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
import Theorems.hex_30.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
import Theorems.hex_d4.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_TorsionForm_mono_2be092ed6a73
import Theorems.hex_fb.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Regular_le_tmax_639e995f5930
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Regular_tmax_le_5df8adbdca5e
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ProvConj
open MeasureTheory _root_.Metric Filter Topology
open ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Regular hiding le_tmax tmax_le
open GroundTheory.Heights₂.Heights.LowerBoundFree ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d}
  {Xo : Set ((Σ k, ι k) → ℂ)} {a : K → ℤ} {w : ((Σ k, ι k) → ℂ) → ℝ}
namespace GlobalTheory.CompanionTheory.Ar.ProvConj
theorem _root_.solution (S : BoundedRegularisationSetting M Xo a w) (hS : S.IsTied) (j : Fin S.B.N) (V U : Set M.Xc) (hV : IsOpen V)
    (hU : IsOpen U) (hUV : closure U ⊆ V) (hVj : V ⊆ S.B.mid j) (η : Fin (S.B.N + 1) → M.Xc → ℝ) (C : ℝ)
    (h : (ext S.B j V U hV hU hUV hVj).IsCutoffFamily η C) : (extS S j V U hV hU hUV hVj η C h).IsTied where
  e1_tendsto_zero := hS.e1_tendsto_zero
  compare := hS.compare.mono fun t ht k k' x hx => by
    have := ht (back S.B j k) (back S.B j k') x
      ⟨ext_mid S.B j V U hV hU hUV hVj k hx.1, ext_mid S.B j V U hV hU hUV hVj k' hx.2⟩
    rw [← ext_phReg S.B j V U hV hU hUV hVj S.ρ t k x, ← ext_phReg S.B j V U hV hU hUV hVj S.ρ t k' x] at this
    exact this
end GlobalTheory.CompanionTheory.Ar.ProvConj
