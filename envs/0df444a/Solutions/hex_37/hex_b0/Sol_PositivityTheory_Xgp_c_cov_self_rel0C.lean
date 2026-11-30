-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.rel0C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:27:57.428291+00:00
-- url     : https://prove2.me/submissions/14ae4dda-8d90-4d2d-ac8c-5632bb91e489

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
import Theorems.hex_9e.hex_52.Thm_PositivityTheory_Xgp_c_cov_self_reg_detFac
import Theorems.hex_3d.hex_e7.Thm_PositivityTheory_Xgp_c_cov_self_rel0
import Theorems.hex_43.hex_05.Thm_PositivityTheory_Xgp_c_cov_self_x_chart_ne_zero_of_goodAt
import Theorems.hex_68.hex_8a.Thm_PositivityTheory_Xgp_c_cov_self_rho_val
import Theorems.hex_44.hex_6f.Thm_PositivityTheory_Xgp_c_cov_self_all_mem
import Theorems.hex_cd.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_mul
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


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
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) {p : Ψ × Fin N}
    (hp : M.blk p = none) :
    detFac j p.2 (valMat M.x zb ((F₁.T p.1)⁻¹ * F₂.T p.1)) * valAt M.x (F₁.υ p) zb =
      rhoC M F₁ F₂ p zb * valAt M.x (F₂.υ p) zb := by
  have hd := reg_detFac hz j p.2 (all_mem hz h₁ h₂ g₁ g₂ p.1)
  rw [← hd.2, ← (reg_mul hz hd.1 (g₁.2.2 p hp).2.1).2, rel0 h₁ h₂ (x_chart_ne_zero_of_goodAt hz g₁) hp,
    (reg_mul hz (regAt_of_val (rho_val hz g₁ g₂ p)) (g₂.2.2 p hp).2.1).2, valAt_eq hz (rho_val hz g₁ g₂ p)]
end PositivityTheory.Xgp.c_cov_self
