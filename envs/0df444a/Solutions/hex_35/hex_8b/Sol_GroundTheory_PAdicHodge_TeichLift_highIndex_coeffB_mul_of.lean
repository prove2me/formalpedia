-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.highIndex_coeffB_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:02:43.038839+00:00
-- url     : https://prove2.me/submissions/2549ae2c-a8f1-4149-a795-610e97cc8a6e

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_a3.hex_ce.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_le_of_le
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_0a.hex_bb.Thm_GroundTheory_PAdicHodge_TeichLift_lowIndex_coeffB_mul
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b c : T.B} {ρ ρ₁ : ℝ} (hρ0 : 0 < ρ) (hρρ₁ : ρ < ρ₁) (hρ₁ : ρ₁ < 1)
    (hb : ConvergesAt (T.coeffB b) ρ) (hb1 : ConvergesAt (T.coeffB b) ρ₁)
    (hc : ConvergesAt (T.coeffB c) ρ) (hc1 : ConvergesAt (T.coeffB c) ρ₁) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) :
    highIndex (T.coeffB (b * c)) ρ = highIndex (T.coeffB b) ρ + highIndex (T.coeffB c) ρ := by
  have hbc := (T.convergesAt_coeffB_mul hρ0 (hρρ₁.trans hρ₁) hb hc).1
  have hbc1 := (T.convergesAt_coeffB_mul (hρ0.trans hρρ₁) hρ₁ hb1 hc1).1
  have hne : ∀ {d : T.B}, d ≠ 0 → ConvergesAt (T.coeffB d) ρ → T.coeffB d ≠ 0 := by
    intro d hd hdc h0
    obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π d
    have hx0 : x ≠ 0 := by rintro rfl; exact hd (T.eq_zero_of_mul_pow (by rw [hx, map_zero]))
    rw [T.coeffB_eq hx] at h0
    apply hx0
    refine (T.zcoeff_eq_zero_iff x).1 (funext fun k => ?_)
    have := congrFun h0 (k - N)
    simpa using this
  have hbc0 : b * c ≠ 0 := by
    intro h
    have hg := (T.convergesAt_coeffB_mul hρ0 (hρρ₁.trans hρ₁) hb hc).2
    rw [h] at hg
    have h' : gaussNorm (T.coeffB (0 : T.B)) ρ = 0 := by
      rw [← map_zero (algebraMap Γ T.B), coeffB_algebraMap, (T.zcoeff_eq_zero_iff 0).2 rfl]
      simp [gaussNorm]
    rw [h'] at hg
    exact (mul_pos (gaussNorm_pos hρ0 hb (hne hb0 hb)) (gaussNorm_pos hρ0 hc (hne hc0 hc))).ne' hg.symm
  obtain ⟨δ1, hδ1, -, h1⟩ := exists_right_nbhd hρ0 hρρ₁ hb hb1 (hne hb0 hb)
  obtain ⟨δ2, hδ2, -, h2⟩ := exists_right_nbhd hρ0 hρρ₁ hc hc1 (hne hc0 hc)
  obtain ⟨δ3, hδ3, hδ3le, h3⟩ := exists_right_nbhd hρ0 hρρ₁ hbc hbc1 (hne hbc0 hbc)
  set ρ' := ρ + min δ1 (min δ2 δ3) / 2
  have hm : 0 < min δ1 (min δ2 δ3) := lt_min hδ1 (lt_min hδ2 hδ3)
  have hρ' : ∀ δ, min δ1 (min δ2 δ3) ≤ δ → ρ' ∈ Set.Ioo ρ (ρ + δ) := fun δ hδ =>
    ⟨by simp only [ρ']; linarith, by simp only [ρ']; linarith⟩
  have hρ'0 : 0 < ρ' := by simp only [ρ']; linarith
  have hρ'1 : ρ' < 1 := by
    have := (hρ' δ3 ((min_le_right _ _).trans (min_le_right _ _))).2; linarith
  have hρ'le : ρ' ≤ ρ₁ := by
    have := (hρ' δ3 ((min_le_right _ _).trans (min_le_right _ _))).2; linarith
  have hbρ' := hb.of_le_of_le hb1 hρ0 (hρ' δ1 (min_le_left _ _)).1.le hρ'le
  have hcρ' := hc.of_le_of_le hc1 hρ0 (hρ' δ1 (min_le_left _ _)).1.le hρ'le
  rw [← (h3 ρ' (hρ' δ3 ((min_le_right _ _).trans (min_le_right _ _)))).1,
    ← (h1 ρ' (hρ' δ1 (min_le_left _ _))).1,
    ← (h2 ρ' (hρ' δ2 ((min_le_right _ _).trans (min_le_left _ _)))).1]
  exact T.lowIndex_coeffB_mul hρ'0 hρ'1 hbρ' hcρ' hb0 hc0
end GroundTheory.PAdicHodge.TeichLift
