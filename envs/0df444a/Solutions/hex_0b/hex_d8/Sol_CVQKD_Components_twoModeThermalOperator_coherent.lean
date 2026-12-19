-- Prove2me | solution 1 for CVQKD.Components.twoModeThermalOperator_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:43.973486+00:00
-- url     : https://prove2.me/submissions/01272771-a25c-4435-a293-f049df034991

import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_58.hex_63.Thm_CVQKD_Components_twoModeThermalOperator_eigen

noncomputable section

section
/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

private theorem twoModeThermalOperator_coeff {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1)
    (x : Space (ABModes 1)) (k : ℕ × ℕ) :
    operator (twoModeThermalOperator r₁ r₂) x (twoOccupation k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) * x (twoOccupation k) := by
  rw [← occupationKet_inner_vector (twoOccupation k) (operator (twoModeThermalOperator r₁ r₂) x)]
  rw [← twoModeBasis_eq_ket, ← ContinuousLinearMap.adjoint_inner_left,
    operator_adjoint, twoModeThermalOperator_eigen h₁₀ h₁₁ h₂₀ h₂₁,
    inner_smul_left, Complex.conj_ofReal, twoModeBasis_eq_ket, occupationKet_inner_vector]

private theorem twoModeThermalCoeff_scale (r₁ r₂ : ℝ) (u : ℂ × ℂ) (k : ℕ × ℕ) :
    twoModeThermalCoherentFactor r₁ r₂ u *
      opticalCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) * opticalCoeff (twoModeAmplitude u) (twoOccupation k) := by
  simp only [twoModeThermalCoherentFactor, opticalCoeff, Complex.ofReal_exp]
  calc
    _ = (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) *
        Complex.exp (((-‖twoModeAmplitude u‖ ^ 2 / 2 : ℝ) : ℂ)) *
        exponentialCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k) := by
      have he : Complex.exp
          (((‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 -
            ‖twoModeAmplitude u‖ ^ 2 : ℝ) : ℂ) / 2) *
          Complex.exp (((-‖twoModeAmplitude (twoModeThermalScale r₁ r₂ u)‖ ^ 2 / 2 : ℝ) : ℂ)) =
          Complex.exp (((-‖twoModeAmplitude u‖ ^ 2 / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simpa only [mul_assoc] using congrArg (fun q : ℂ =>
        (((1 - r₁) * (1 - r₂) : ℝ) : ℂ) * q *
          exponentialCoeff (twoModeAmplitude (twoModeThermalScale r₁ r₂ u)) (twoOccupation k)) he
    _ = _ := by
      simp only [exponentialCoeff, Fintype.prod_prod_type, Fin.prod_univ_one,
        Fin.prod_univ_two, twoModeAmplitude_zero, twoModeAmplitude_one,
        twoOccupation_zero, twoOccupation_one, twoModeThermalScale, mul_pow,
        twoModeThermalWeight, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
end CVQKD.Components
end

/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem solution {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (u : ℂ × ℂ) :
    operator (twoModeThermalOperator r₁ r₂) (twoModeCoherent u) =
      twoModeThermalCoherentFactor r₁ r₂ u •
        twoModeCoherent (twoModeThermalScale r₁ r₂ u) := by
  apply lp.ext
  funext d
  obtain ⟨k, rfl⟩ := twoOccupation.surjective d
  rw [twoModeThermalOperator_coeff h₁₀ h₁₁ h₂₀ h₂₁]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, twoModeCoherent, opticalCoherent_apply]
  exact (twoModeThermalCoeff_scale r₁ r₂ u k).symm
