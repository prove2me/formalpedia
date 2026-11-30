-- Prove2me | solution 1 for GlobalTheory.T.height_lower_bound_chart_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:40.99716+00:00
-- url     : https://prove2.me/submissions/ea61ed27-0f90-404c-a8f5-fb4c2dda274c

import Mathlib
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_height_ge_of_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y → ∀ (a : K → ℤ) (u : Ω) (q m : ℕ), 0 < q → 0 < m → (m : Ω) * u ^ q ∈ chartLatNm y a q → ∀ (φ : ((Σ k, ι k) → ℂ) → ℝ) (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), ∀ val : L, val ≠ 0 → HasVal y a u w val → (Module.finrank ℚ L : ℝ)⁻¹ * (∑ σ : L →+* ℂ, (φ (fun p => σ (w p)) - Real.log ‖σ val‖)) - Real.log m / q ≤ ptHt (fun k => (a k : ℝ)) φ L w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Ht.SecLow.height_ge_of_section | exact GlobalTheory.CompanionTheory.Ar.Ht.SecLow.height_ge_of_section | (intros; apply GlobalTheory.CompanionTheory.Ar.Ht.SecLow.height_ge_of_section <;> assumption)
end _root_.GlobalTheory.T
