-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Free.phT_sub_ph_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:16:06.692401+00:00
-- url     : https://prove2.me/submissions/f4fee082-0739-4fbb-9091-e402cb58748c

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree
import Theorems.hex_ea.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_exp_one_le_rW
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Free
variable {e : ℕ} {σ : Type}
namespace GlobalTheory.CompanionTheory.Ar.Small.Free
theorem _root_.solution (S : PB.AnSys e σ) (a : σ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ S.t₀)
    {y : S.X} (hy : y ∈ S.open') :
    0 ≤ S.phT a t y - S.ph a y ∧
      S.phT a t y - S.ph a y ≤ t ^ ((1 : ℝ) / 3) + |epsT S.C t| * rW S.L S.s y := by
  obtain ⟨-, -, h3, -, -, -, h7, -⟩ := (S.reg a).2.2 t ht ht'
  have hr : 0 ≤ rW S.L S.s y := (Real.exp_pos 1).le.trans (exp_one_le_rW S y)
  refine ⟨sub_nonneg.2 (h3 y hy), ?_⟩
  have h8 := h7 y hy
  have h9 : epsT S.C t * rW S.L S.s y ≤ |epsT S.C t| * rW S.L S.s y :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hr
  linarith
end GlobalTheory.CompanionTheory.Ar.Small.Free
