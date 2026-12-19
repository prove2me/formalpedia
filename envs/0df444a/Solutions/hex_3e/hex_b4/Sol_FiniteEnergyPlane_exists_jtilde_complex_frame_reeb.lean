-- Prove2me | solution 1 for FiniteEnergyPlane.exists_jtilde_complex_frame_reeb
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:10:20.029552+00:00
-- url     : https://prove2.me/submissions/2f27ad18-11e9-48b5-b972-16030aa54089

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_fe.hex_54.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame
import Theorems.hex_9e.hex_58.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec



namespace FiniteEnergyPlane

open scoped ContDiff

lemma tjf_xiCoordC_zero (H : V 1 → ℝ) (x : V 1) : xiCoordC H x 0 = 0 := by
  have hc : xiCoordC H x 0 =
      ⟨HryniewiczCriterion.omega0 (0 : V 1) (HryniewiczCriterion.xiFrame2 H x),
        HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) (0 : V 1)⟩ := rfl
  rw [hc]
  apply Complex.ext <;> simp [HryniewiczCriterion.omega0]

theorem exists_jtilde_complex_frame_reeb_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ∀ x ∈ energySurface H, Ψ x x = (1 / 2, 0) ∧ Ψ x (reeb H x) = (Complex.I, 0) := by
  obtain ⟨Φ, Ψ, σ, h1, h2, h3, h4, h5, -, h7, h8⟩ := exists_jtilde_complex_frame H hH J hJ
  refine ⟨Φ, Ψ, h1, h2, h3, h4, h5, fun x hx => ?_⟩
  obtain ⟨-, hl, hd, -⟩ := reeb_spec H hH x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨e1, e2⟩ := h8 x hx (reeb H x) hd
  have hR : Ψ x (reeb H x) = (Complex.I, 0) := by
    have hp : piXi H x (reeb H x) = 0 := by simp [piXi, hl]
    rw [hp, tjf_xiCoordC_zero] at e2
    have him := congrArg Complex.im e2
    have hre := congrArg Complex.re e2
    simp at him hre
    have hi : (Ψ x (reeb H x)).2.im = 0 := him.resolve_right (h7 x hx).ne'
    rw [hi] at hre
    refine Prod.ext (by rw [e1, hl]; simp) (Complex.ext (by simpa using hre.symm) (by simpa using hi))
  refine ⟨?_, hR⟩
  have hpr : proj H x = x := by
    simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos
  have hsc : scaleToS H x = 1 := by
    have h : (scaleToS H x - 1) • x = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact hpr
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hx0)
  have hj := (jtilde_apply_radial_reeb_xi H hH J x hx0).1
  rw [hpr, hsc, inv_one, one_smul] at hj
  have h9 : Complex.I • Ψ x ((2 : ℝ) • x) = (Complex.I, 0) := by
    rw [← h3 x hx0 (Complex.I • Ψ x ((2 : ℝ) • x)), h5 x hx0, h4 x hx0, hj, hR]
  rw [map_smul] at h9
  have a1 := congrArg Prod.fst h9
  have a2 := congrArg Prod.snd h9
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, mul_eq_zero,
    Complex.I_ne_zero, false_or] at a1 a2
  refine Prod.ext ?_ ?_
  · have := mul_left_cancel₀ Complex.I_ne_zero (a1.trans (mul_one _).symm)
    push_cast at this
    show (Ψ x x).1 = 1 / 2
    linear_combination this / 2
  · exact a2.resolve_left (by norm_num)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ∀ x ∈ energySurface H, Ψ x x = (1 / 2, 0) ∧ Ψ x (reeb H x) = (Complex.I, 0) :=
  exists_jtilde_complex_frame_reeb_aux H hH J hJ
