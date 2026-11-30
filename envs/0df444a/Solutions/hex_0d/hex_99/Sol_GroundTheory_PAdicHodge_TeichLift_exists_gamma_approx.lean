-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_gamma_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:57:34.445778+00:00
-- url     : https://prove2.me/submissions/a8c605b0-c376-4500-aab5-8b07d6f0c341

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_d7.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx
import Theorems.hex_02.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_nonneg_part
import Theorems.hex_5f.hex_75.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_neg_part_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_87.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sub_comm
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {z : T.RobbaExt ρ1} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ ρ, T.extNorm ρ1 ρ z ≤ C) (σ : Set.Ioc (0 : ℝ) ρ1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ (X : Γ) (hX : algebraMap Γ T.B X ∈ T.Econ ρ1),
      (∀ m : ℕ, ‖T.coeff X m‖ * (ρ1 : ℝ) ^ (m : ℤ) ≤ C + 1) ∧
      ∀ ρ : Set.Ioc (0 : ℝ) ρ1, (σ : ℝ) ≤ ρ →
        T.extNorm ρ1 ρ (z - ((⟨_, hX⟩ : T.Econ ρ1) : T.RobbaExt ρ1)) ≤
          max ε ((C + 1) * (σ / ρ)) := by
  obtain ⟨b, hb⟩ := T.exists_approx z σ hε
  have hbn : ∀ ρ : Set.Ioc (0 : ℝ) ρ1, (σ : ℝ) ≤ ρ → gaussNorm (T.coeffB b) ρ ≤ C + 1 := by
    intro ρ hρ
    rw [← extNorm_coe]
    have := T.extNorm_add_le ρ z ((b : T.RobbaExt ρ1) - z)
    rw [add_sub_cancel, T.extNorm_sub_comm] at this
    exact this.trans (max_le ((hz ρ).trans (by linarith)) ((hb ρ hρ).le.trans (by linarith)))
  obtain ⟨X, hX1, hX2, hX3⟩ := T.exists_nonneg_part (b : T.B)
  have hwX : ∀ k : ℤ, ‖T.zcoeff X k‖ * (ρ1 : ℝ) ^ k ≤ ‖T.coeffB b k‖ * (ρ1 : ℝ) ^ k := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · rw [hX1 k hk]
    · rw [T.zcoeff_of_neg _ hk, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (zpow_pos ρ1.2.1 k).le
  have hXc : ConvergesAt (T.zcoeff X) ρ1 := by
    have hb1 : ConvergesAt (T.coeffB b) ρ1 := b.2
    refine squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (zpow_pos ρ1.2.1 k).le) hwX hb1
  have hX : algebraMap Γ T.B X ∈ T.Econ ρ1 := by
    rw [mem_Econ, coeffB_algebraMap]; exact hXc
  refine ⟨X, hX, fun m => ?_, fun ρ hρ => ?_⟩
  · have h1 := hwX m
    rw [zcoeff_natCast] at h1
    exact h1.trans (((T.convergesAt_rad ρ1 b (topRad ρ1)).le_gaussNorm _).trans
      (hbn (topRad ρ1) σ.2.2))
  · have hc : (b : T.B) - algebraMap Γ T.B X ∈ T.Econ ρ1 := (T.Econ ρ1).sub_mem b.2 hX
    have hσ : 0 < (σ : ℝ) := σ.2.1
    have hw : ∀ k : ℤ, ‖T.coeffB ((b : T.B) - algebraMap Γ T.B X) k‖ * (σ : ℝ) ^ k ≤ C + 1 := by
      intro k
      rcases le_or_gt 0 k with hk | hk
      · rw [hX3 k hk, norm_zero, zero_mul]; linarith
      · rw [hX2 k hk]
        exact ((T.convergesAt_rad ρ1 b σ).le_gaussNorm k).trans (hbn σ le_rfl)
    have hneg := T.gaussNorm_neg_part_le hσ hρ (by linarith) hX3 hw
    have e : z - ((⟨_, hX⟩ : T.Econ ρ1) : T.RobbaExt ρ1) =
        (z - (b : T.RobbaExt ρ1)) + ((⟨_, hc⟩ : T.Econ ρ1) : T.RobbaExt ρ1) := by
      rw [show ((⟨_, hc⟩ : T.Econ ρ1)) = b - ⟨_, hX⟩ from Subtype.ext rfl, Completion.coe_sub]
      ring
    rw [e]
    refine (T.extNorm_add_le ρ _ _).trans (max_le_max (hb ρ hρ).le ?_)
    rw [extNorm_coe]
    exact hneg
end GroundTheory.PAdicHodge.TeichLift
