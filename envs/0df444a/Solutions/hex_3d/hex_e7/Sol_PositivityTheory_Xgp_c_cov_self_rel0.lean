-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.rel0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:38.071136+00:00
-- url     : https://prove2.me/submissions/7c6db01f-71e7-4d9f-bd3c-30f194008d21

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_fc.hex_dc.Thm_PositivityTheory_Xgp_c_cov_self_rho_mul
import Theorems.hex_45.hex_8d.Thm_PositivityTheory_Xgp_c_cov_self_detFac_chg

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
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution (h₁ : M.IsFrame F₁) (h₂ : M.IsFrame F₂) (c₁ : ∀ k, M.x ⟨k, F₁.c k⟩ ≠ 0) {p : Ψ × Fin N}
    (hp : M.blk p = none) : detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1) * F₁.υ p = rho M F₁ F₂ p * F₂.υ p := by
  have hA₁ : (∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ (c₁ k')
  have e1 := h₁.2.2.2 p hp
  have e2 := h₂.2.2.2 p hp
  rw [detFac_chg h₁ h₂, ← rho_mul (F₂ := F₂) c₁] at e2
  apply mul_left_cancel₀ hA₁
  linear_combination (-detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1)) * e1 + e2
end PositivityTheory.Xgp.c_cov_self
