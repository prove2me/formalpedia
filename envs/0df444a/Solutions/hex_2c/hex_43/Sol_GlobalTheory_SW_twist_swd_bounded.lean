-- Prove2me | solution 1 for GlobalTheory.SW.twist_swd_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:02.524909+00:00
-- url     : https://prove2.me/submissions/3b2f542b-4f4e-4b85-86a8-18be88b620bd

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicitStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_4c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceInvariantNormBoundedStatement
import Definitions.hex_43.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalMatrixMoveAdmissibleUniformLevelStatement
import Definitions.hex_30.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistedSiegelWeilDifferenceBounded
import Theorems.hex_57.hex_e6.Thm_GlobalTheory_SW_TwistBound_isSB_of_adm
import Theorems.hex_19.hex_ea.Thm_GlobalTheory_SW_TwistBound_bounded_of_adm
import Theorems.hex_0e.hex_d6.Thm_GlobalTheory_SW_TwistBound_exists_moved
import Theorems.hex_d5.hex_69.Thm_GlobalTheory_SW_TwistBound_detIm_nonneg
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_SW_Cusp_isSB_of_adm
import Theorems.hex_f6.hex_fc.Thm_GlobalTheory_SW_InvBound_detIm_nonneg
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SW_twist_admissible
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_T_exists_rational_matrix_move_admissible_uniform_level
import Theorems.hex_0b.hex_81.Thm_GlobalTheory_T_siegelWeil_difference_invariant_norm_bounded
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
open TwistBound
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → 4 * (N + 1) < n → SWAt Ψ n N → ∀ (M R : ℕ) (φ : Fam E n (N + 1)), admitted M R φ → ∃ C : ℝ, ∀ 𝔛 : Lt E (N + 1), 𝔛.FG → Agree (R * M) 𝔛 (stdL E (N + 1)) → ∀ Z ∈ Hn Ψ (N + 1), gidx 𝔛 ^ ((n : ℝ) / 2) * ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z ^ ((n : ℝ) / 2) ≤ C := by
  intro E _ _ _ Ψ hΨ n N hn hN hSW M R φ hφ
  obtain ⟨B, hB0, hB⟩ := bounded_of_adm hφ
  obtain ⟨c, C₁, -, h1⟩ := GlobalTheory.T.exists_rational_matrix_move_admissible_uniform_level E (N + 1)
  obtain ⟨C₂, h2⟩ := GlobalTheory.T.siegelWeil_difference_invariant_norm_bounded E Ψ hΨ n N hn hN hSW M (R * c)
  refine ⟨max C₁ 0 ^ ((n : ℝ) / 2) * (C₂ * B), fun 𝔛 hfg hag Z hZ => ?_⟩
  obtain ⟨a, ha, hidx, hadm⟩ := h1 n M R φ 𝔛 hφ hfg hag
  obtain ⟨-, -, -, hpos, ⟨R', hR'⟩, -⟩ := twist_admissible E n (N + 1) M R φ 𝔛 hφ hfg hag
  obtain ⟨Z', hZ', e1, e2⟩ := exists_moved hΨ hn hN hφ.pos.1 (fun Λ hΛ => isSB_of_adm hR' hΛ) ha
    (fun Λ hΛ => isSB_of_adm hadm hΛ) hZ
  have h3 := h2 _ hadm B (fun Λ hΛ x => by
    unfold twist
    split_ifs
    · exact hB Λ hΛ _
    · simpa using hB0) Z' hZ'
  have hD := detIm_nonneg hZ
  replace h3 : ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z' ^ ((n : ℝ) / 2) ≤ C₂ * B := by
    rw [← e1]; exact h3
  rw [e2, Real.mul_rpow (abs_nonneg _) hD] at h3
  have h4 : gidx 𝔛 ^ ((n : ℝ) / 2) ≤
      max C₁ 0 ^ ((n : ℝ) / 2) * |((Algebra.norm ℚ a.det : ℚ) : ℝ)| ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (le_max_right _ _) (abs_nonneg _)]
    exact Real.rpow_le_rpow hpos.le
      (hidx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) (by positivity)
  have h5 : 0 ≤ max C₁ 0 ^ ((n : ℝ) / 2) := Real.rpow_nonneg (le_max_right _ _) _
  calc _ ≤ (max C₁ 0 ^ ((n : ℝ) / 2) * |((Algebra.norm ℚ a.det : ℚ) : ℝ)| ^ ((n : ℝ) / 2)) *
        ‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ * detIm Z ^ ((n : ℝ) / 2) := by gcongr
    _ = max C₁ 0 ^ ((n : ℝ) / 2) * (‖swd Ψ M (twist R 𝔛 φ) Z 0 0‖ *
        (|((Algebra.norm ℚ a.det : ℚ) : ℝ)| ^ ((n : ℝ) / 2) * detIm Z ^ ((n : ℝ) / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5
end GlobalTheory.SW
