-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.wt_le_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:34.538968+00:00
-- url     : https://prove2.me/submissions/e9eb002d-edc4-48b1-9a84-18e4456abd91

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution {a l ζ : ℝ} (ha : 0 < a) (hl : l ≠ 0) (h : |ζ| < |l| / 2) :
    wt a l ζ ≤ 2 * a / |l| := by
  have hlp : 0 < |l| := abs_pos.2 hl
  have h1 : |l| / 2 ≤ |ζ - l| := by
    have := abs_sub_abs_le_abs_sub l ζ
    rw [abs_sub_comm l ζ] at this
    linarith
  have hy : |l| / (2 * a) ≤ |ζ - l| / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith
  have hy0 : 0 < |l| / (2 * a) := by positivity
  set y := |ζ - l| / a with hydef
  have hypos : 0 < y := lt_of_lt_of_le hy0 hy
  have h2 : ((1 + y) ^ 2)⁻¹ ≤ y⁻¹ := by
    apply inv_anti₀ hypos
    nlinarith
  have h3 : y⁻¹ ≤ (|l| / (2 * a))⁻¹ := inv_anti₀ hy0 hy
  have h4 : (|l| / (2 * a))⁻¹ = 2 * a / |l| := inv_div _ _
  calc wt a l ζ = ((1 + y) ^ 2)⁻¹ := rfl
    _ ≤ 2 * a / |l| := by rw [← h4]; exact h2.trans h3
end GlobalTheory.CompanionTheory.Parseval.OneDim
