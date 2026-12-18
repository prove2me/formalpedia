-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_iteratedFDeriv_exp_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:23:10.622911+00:00
-- url     : https://prove2.me/submissions/e8ffc756-ac9a-4bf3-98ae-9c4a1c501a5e

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! # E: derivatives of `(a, x) ↦ e^{2a} x` are `O(e^{2a})` over `S`. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

namespace KBCE

variable {n : ℕ}

lemma contDiff_es : ContDiff ℝ ∞ (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) :=
  ((ContDiff.comp Real.contDiff_exp (contDiff_const.mul contDiff_fst)).smul contDiff_snd)

lemma iteratedFDeriv_es_shift (i : ℕ) (p : ℝ × V n) (a : ℝ) :
    iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) (p + (a, 0)) =
      Real.exp (2 * a) • iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) p := by
  rw [← iteratedFDeriv_comp_add_right, show (fun z : ℝ × V n =>
      Real.exp (2 * (z + (a, (0 : V n))).1) • (z + (a, (0 : V n))).2) =
      Real.exp (2 * a) • (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) from funext fun z => by
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Pi.smul_apply, smul_smul, mul_add,
      Real.exp_add]
    congr 1; ring]
  exact iteratedFDeriv_const_smul_apply (contDiff_es.contDiffAt.of_le (by exact_mod_cast le_top))

theorem es_aux (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (i : ℕ) :
    ∃ K : ℝ, ∀ a : ℝ, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) (a, x)‖ ≤
        K * Real.exp (2 * a) := by
  have hc := isCompact_energySurface H hH
  have hcont : ContinuousOn (fun x : V n =>
      ‖iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) ((0 : ℝ), x)‖)
      (energySurface H) :=
    ((contDiff_es.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.prodMk continuous_id)).norm.continuousOn
  obtain ⟨K, hK⟩ := (hc.image_of_continuousOn hcont).bddAbove
  refine ⟨K, fun a x hx => ?_⟩
  have h := iteratedFDeriv_es_shift i ((0 : ℝ), x) a
  simp only [Prod.mk_add_mk, zero_add, add_zero] at h
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hK ⟨x, hx, rfl⟩) (Real.exp_pos _).le

end KBCE

end

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (i : ℕ) :
    ∃ K : ℝ, ∀ a : ℝ, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) (a, x)‖ ≤
        K * Real.exp (2 * a) :=
  KBCE.es_aux H hH i
