-- Prove2me | solution 1 for GlobalTheory.SW.InvBound.bound_high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:18.41689+00:00
-- url     : https://prove2.me/submissions/a5c5764a-37e3-4c09-a89b-d44c93c64a36

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_53.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaEisensteinConvergeBoundedStatement
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DecayOfVanishingAtCuspsStatement
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleLatticeFamilyHermitianWeilActionStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatSwdStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SwdTendstoZeroAtCuspsStatement
import Definitions.hex_22.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsUnitaryMoveHermitianHalfSpaceHighStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_65.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceInvariantNormBounded
import Theorems.hex_15.hex_7e.Thm_GlobalTheory_SW_InvBound_chiH_eq_one
import Theorems.hex_14.hex_87.Thm_GlobalTheory_SW_InvBound_exists_common_level
import Theorems.hex_77.hex_89.Thm_GlobalTheory_SW_InvBound_differentiableOn_of_isHeat
import Theorems.hex_e8.hex_dc.Thm_GlobalTheory_SW_Base_one_mem_UU
import Theorems.hex_d2.hex_ad.Thm_GlobalTheory_SW_HaarAlg_exists_common_level
import Theorems.hex_76.hex_72.Thm_GlobalTheory_SW_Model_one_mem_UU
import Theorems.hex_3f.hex_12.Thm_GlobalTheory_SW_finite_cls_and_stab
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_c2.hex_07.Thm_GlobalTheory_T_hermitianTheta_eisenstein_converge_bounded
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_T_isHeat_swd_of_adm
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_T_siegelWeilDifference_automorphy_linearity
import Theorems.hex_0a.hex_44.Thm_GlobalTheory_T_tendsto_swd_pushZ_atTop_zero
import Theorems.hex_7d.hex_c4.Thm_GlobalTheory_T_weil_action_level_supNorm_uniform_in_lattice
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_38.hex_3c.Thm_P2M_GlobalTheory_T_decay_of_vanishing_at_cusps__97d5fc80e808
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
open GlobalTheory.SW.InvBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.InvBound
theorem _root_.solution (hΨ : IsType Ψ) (hn : Even n) (hN : 4 * (N + 1) < n) (hS : SWAt Ψ n N)
    (M R : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ φ : Fam E n (N + 1), admitted M R φ → ∀ B : ℝ,
      (∀ Λ ∈ Vset E n M, ∀ x, ‖φ Λ x‖ ≤ B) → ∀ Z ∈ HnGe Ψ (N + 1) δ,
        ‖swd Ψ M φ Z 0 0‖ * detIm Z ^ ((n : ℝ) / 2) ≤ C * B := by
  by_cases hMR : 0 < M ∧ 0 < R
  swap
  · exact ⟨0, fun φ hφ => (hMR hφ.pos).elim⟩
  obtain ⟨hM, hR⟩ := hMR
  haveI : Finite (Cls E n M) := (finite_cls_and_stab E n M hM).1
  haveI := Fintype.ofFinite (Cls E n M)
  obtain ⟨R₀, hR₀, hL⟩ := exists_common_level (E := E) (n := n) (N := N + 1) hM hR
  obtain ⟨C₁, hC₁⟩ := GlobalTheory.T.hermitianTheta_eisenstein_converge_bounded E Ψ hΨ n (N + 1) hn hN R₀ (δ / 4) hR₀ (by positivity)
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.decay_of_vanishing_at_cusps' E Ψ hΨ (N + 1) (2 * R₀ ^ 2) δ ((n : ℝ) / 2) (Nat.succ_pos N)
    (by positivity) hδ (by positivity)
  obtain ⟨R', C', -, hsb⟩ := GlobalTheory.T.weil_action_level_supNorm_uniform_in_lattice E Ψ hΨ n (N + 1) hn 1 R one_pos hR
  refine ⟨C₂ * ((∑ c : Cls E n M, ‖(wt M (Quot.out c).1 : ℂ)‖) * (2 * C₁)),
    fun φ hφ B hB Z hZ => ?_⟩
  have hSB : ∀ Λ ∈ Vset E n M, IsSB (φ Λ) := fun Λ hΛ =>
    (hsb M Λ hΛ 1 Base.one_mem_UU (fun i j => by
      by_cases h : i = j <;> simp [h, isIntegral_one, isIntegral_zero])
      (φ Λ) ⟨hφ.supp Λ hΛ, hφ.per Λ hΛ⟩).1
  rw [mul_assoc]
  refine hC₂ (fun Z => swd Ψ M φ Z 0 0) _ ?_ ?_ ?_ ?_ Z hZ
  · exact differentiableOn_of_isHeat (GlobalTheory.T.isHeat_swd_of_adm E Ψ hΨ n (N + 1) hn hN M R φ hφ)
  · intro y hy hc W hW
    have h := (GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n (N + 1) hn hN M φ hM hSB W hW).2.1
      (((2 * R₀ ^ 2 : ℕ) : E) • y) (by
        conv_rhs => rw [← hc]
        ext i j; simp [ccT, cc])
    change swd Ψ M φ _ 0 0 = swd Ψ M φ W 0 0
    rw [← h]
    unfold swd classSum
    refine finsum_congr fun c => ?_
    have : (fun x => chiH Ψ (((2 * R₀ ^ 2 : ℕ) : E) • y) x * φ (Quot.out c).1 x) =
        φ (Quot.out c).1 := by
      funext x
      by_cases hx : φ (Quot.out c).1 x = 0
      · rw [hx, mul_zero]
      · rw [chiH_eq_one hΨ R₀ hy hc ((hL φ hφ c).1 x hx), one_mul]
    simp only [this]
  · intro W hW
    unfold swd classSum
    rw [finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨-, h1, h2⟩ := hC₁ _ (hL φ hφ c) B (hB _ (Quot.out c).2) W hW
    refine (norm_sub_le _ _).trans ?_
    linarith
  · exact GlobalTheory.T.tendsto_swd_pushZ_atTop_zero E Ψ hΨ n N hn hN hS M R φ hφ
end GlobalTheory.SW.InvBound
