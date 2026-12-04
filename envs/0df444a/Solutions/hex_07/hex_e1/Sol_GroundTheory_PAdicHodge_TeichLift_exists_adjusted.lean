-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_adjusted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:08.408267+00:00
-- url     : https://prove2.me/submissions/ef8b51ac-e117-4126-9777-f267bff8260a

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_1c.hex_e4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_pow
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {g y a b : T.RobbaExt ρ0} (hab : a * g + b * y = 1) {s : ℝ} (hs : 0 ≤ s)
    (hg1 : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, s ≤ ρ → T.extNorm ρ0 ρ g = 1)
    (hgW : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, s ≤ ρ → T.extNorm ρ0 ρ (g - 1) ≤ s / ρ)
    (σ : Set.Ioc (0 : ℝ) ρ0) (hσ : 2 * s ≤ σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' b' : T.RobbaExt ρ0, a' * g + b' * y = 1 ∧ ∀ ρ : Set.Ioc (0 : ℝ) ρ0, (σ : ℝ) ≤ ρ →
      T.extNorm ρ0 ρ b' ≤ ε ∧ T.extNorm ρ0 ρ (b' * y) ≤ ε ∧
        T.extNorm ρ0 ρ (a' - 1) ≤ max ε (s / ρ) := by
  set β := max (T.extNorm ρ0 σ b) (T.extNorm ρ0 (topRad ρ0) b)
  set γ := max 1 (max (T.extNorm ρ0 σ y) (T.extNorm ρ0 (topRad ρ0) y))
  have hβ0 : 0 ≤ β := le_max_of_le_left (T.extNorm_nonneg _ _)
  have hγ1 : 1 ≤ γ := le_max_left _ _
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (β * γ + 1) by positivity)
    (show (1 : ℝ) / 2 < 1 by norm_num)
  set W := g - 1
  set t := b * ∑ j ∈ Finset.range K, (-W) ^ j
  refine ⟨a + t * y, b * (-W) ^ K, ?_, fun ρ hρ => ?_⟩
  · have hgs : g * ∑ j ∈ Finset.range K, (-W) ^ j = 1 - (-W) ^ K := by
      rw [← mul_neg_geom_sum (-W) K]
      congr 1
      simp [W]
    have : t * g = b - b * (-W) ^ K := by
      rw [show t * g = b * (g * ∑ j ∈ Finset.range K, (-W) ^ j) by simp only [t]; ring, hgs]
      ring
    linear_combination hab + y * this
  have hsρ : s ≤ ρ := by linarith [σ.2.1, hσ, hρ]
  have hρ0 := rad_pos ρ0 ρ
  have hW : T.extNorm ρ0 ρ W ≤ 1 / 2 := by
    refine (hgW ρ hsρ).trans ?_
    rw [div_le_iff₀ hρ0]
    linarith
  have hb : T.extNorm ρ0 ρ b ≤ β := T.extNorm_le_max σ (topRad ρ0) ρ hρ ρ.2.2 b
  have hy : T.extNorm ρ0 ρ y ≤ γ :=
    (T.extNorm_le_max σ (topRad ρ0) ρ hρ ρ.2.2 y).trans (le_max_right _ _)
  have hWK : T.extNorm ρ0 ρ ((-W) ^ K) ≤ (1 / 2) ^ K := by
    rw [extNorm_pow, extNorm_neg]
    exact pow_le_pow_left₀ (T.extNorm_nonneg _ _) hW K
  have hsmall : β * γ * (1 / 2) ^ K ≤ ε := by
    have h1 : (1 / 2 : ℝ) ^ K * (β * γ + 1) < ε := by
      rw [lt_div_iff₀ (by positivity)] at hK; exact hK
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) K, mul_nonneg hβ0 (zero_le_one.trans hγ1)]
  have hb' : T.extNorm ρ0 ρ (b * (-W) ^ K) ≤ β * (1 / 2) ^ K := by
    rw [extNorm_mul]
    exact mul_le_mul hb hWK (T.extNorm_nonneg _ _) hβ0
  have hby : T.extNorm ρ0 ρ (b * (-W) ^ K * y) ≤ ε := by
    rw [extNorm_mul]
    calc T.extNorm ρ0 ρ (b * (-W) ^ K) * T.extNorm ρ0 ρ y ≤ β * (1 / 2) ^ K * γ :=
          mul_le_mul hb' hy (T.extNorm_nonneg _ _) (by positivity)
      _ = β * γ * (1 / 2) ^ K := by ring
      _ ≤ ε := hsmall
  refine ⟨hb'.trans ?_, hby, ?_⟩
  · calc β * (1 / 2) ^ K ≤ β * γ * (1 / 2) ^ K := by
          have := pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) K
          nlinarith [mul_nonneg (mul_nonneg hβ0 this) (sub_nonneg.2 hγ1)]
      _ ≤ ε := hsmall
  ·
    have e : (a + t * y - 1) * g = -(b * (-W) ^ K * y + W) := by
      have hgs : g * ∑ j ∈ Finset.range K, (-W) ^ j = 1 - (-W) ^ K := by
        rw [← mul_neg_geom_sum (-W) K]
        congr 1
        simp [W]
      have : t * g = b - b * (-W) ^ K := by
        rw [show t * g = b * (g * ∑ j ∈ Finset.range K, (-W) ^ j) by simp only [t]; ring, hgs]
        ring
      linear_combination hab + y * this
    have e2 := congrArg (T.extNorm ρ0 ρ) e
    rw [extNorm_mul, hg1 ρ hsρ, mul_one, extNorm_neg] at e2
    rw [e2]
    exact (T.extNorm_add_le ρ _ _).trans (max_le_max hby (hgW ρ hsρ))
end GroundTheory.PAdicHodge.TeichLift
