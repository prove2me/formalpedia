-- Prove2me | solution 1 for UnitaryProducts.PaperProof.between_periods_phase_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:29.039376+00:00
-- url     : https://prove2.me/submissions/0617c262-35be-4188-8691-04dd74c3d8c9

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_5d.hex_ea.Thm_UnitaryProducts_PaperProof_periodic_phase_spectrum
public import Theorems.hex_b9.hex_e9.Thm_UnitaryProducts_PaperProof_spectral_span_le
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w) :
    Complex.exp (-I * ((-spectralBottom (-H) : ℝ) : ℂ)) ∈ spectrum ℂ (evol H 1) ∧
    Complex.exp (-I * ((spectralBottom H + 2 * π : ℝ) : ℂ)) ∈ spectrum ℂ (evol H 1) ∧
    (∀ θ ∈ Ioo ((-spectralBottom (-H))) (spectralBottom H + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∉ spectrum ℂ (evol H 1)) ∧
    0 < spectralBottom H + 2 * π - (-spectralBottom (-H)) ∧
    2 * π - w ≤ spectralBottom H + 2 * π - (-spectralBottom (-H)) := by
  have hspan := spectral_span_le hH hwidth
  refine ⟨(periodic_phase_spectrum hH _).mpr
      ⟨_, (isGreatest_spectralTop hH).1, 0, by simp⟩,
    (periodic_phase_spectrum hH _).mpr
      ⟨_, (isLeast_spectralBottom hH).1, 1, by simp⟩, ?_, by linarith, by linarith⟩
  intro θ hθ hmem
  obtain ⟨x, hx, n, he⟩ := (periodic_phase_spectrum hH θ).mp hmem
  have hxlo := (isLeast_spectralBottom hH).2 hx
  have hxhi := (isGreatest_spectralTop hH).2 hx
  by_cases hn : n ≤ 0
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have hp := mul_le_mul_of_nonneg_right hn' two_pi_pos.le
    linarith [hθ.1]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp := mul_le_mul_of_nonneg_right hn' two_pi_pos.le
    linarith [hθ.2]
end UnitaryProducts.PaperProof
