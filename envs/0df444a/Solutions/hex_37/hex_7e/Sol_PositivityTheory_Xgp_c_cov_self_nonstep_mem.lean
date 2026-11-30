-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.nonstep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:19:24.459535+00:00
-- url     : https://prove2.me/submissions/b0c88f29-eb42-4109-b6f7-6f79d96a4a59

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_88.hex_bc.Thm_PositivityTheory_Xgp_c_cov_self_regAt_of_val
import Theorems.hex_3d.hex_e7.Thm_PositivityTheory_Xgp_c_cov_self_rel0
import Theorems.hex_43.hex_05.Thm_PositivityTheory_Xgp_c_cov_self_x_chart_ne_zero_of_goodAt
import Theorems.hex_68.hex_8a.Thm_PositivityTheory_Xgp_c_cov_self_rho_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
variable {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h₁ : M.IsFrame F₁) (h₂ : M.IsFrame F₂)
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) (τ : Ψ) (i : Fin N)
    (hi : ¬ IsProperStep N j i) : detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) ∈ regRing M.x zb := by
  have hp : M.blk (τ, i) = none := (M.blk_none _).2 hi
  have r := rel0 h₁ h₂ (x_chart_ne_zero_of_goodAt hz g₁) hp
  have e : detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) = rho M F₁ F₂ (τ, i) * F₂.υ (τ, i) * (F₁.υ (τ, i))⁻¹ := by
    rw [← r, mul_inv_cancel_right₀ (g₁.2.2 _ hp).1]
  rw [e]
  exact Subring.mul_mem _ (Subring.mul_mem _ (regAt_of_val (rho_val hz g₁ g₂ _)) (g₂.2.2 _ hp).2.1)
    (g₁.2.2 _ hp).2.2
end PositivityTheory.Xgp.c_cov_self
