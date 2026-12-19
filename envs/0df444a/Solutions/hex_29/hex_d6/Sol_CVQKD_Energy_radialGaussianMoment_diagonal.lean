-- Prove2me | solution 1 for CVQKD.Energy.radialGaussianMoment_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:30.169621+00:00
-- url     : https://prove2.me/submissions/3c0978b9-17c3-4933-a0e9-5f2e8af53dea

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments

noncomputable section

section
/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem radialGaussianMoment_eq_gamma (m k : ℕ) :
    radialGaussianMoment m k =
      (1 / 2 : ℝ) * Real.Gamma (((2 * m - 1 + k : ℕ) : ℝ) / 2 + 1 / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m - 1 + k : ℕ))
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  convert! h using 1
  congr 2
  ring
end CVQKD.Energy
end

/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    radialGaussianMoment m (2 * L) = (1 / 2 : ℝ) * (m + L - 1).factorial := by
  rw [radialGaussianMoment_eq_gamma]
  have hn : (2 * m - 1 + 2 * L : ℕ) = 2 * (m + L - 1) + 1 := by omega
  rw [hn]
  push_cast
  have he : (2 * ((m + L - 1 : ℕ) : ℝ) + 1) / 2 + 1 / 2 =
      ((m + L - 1 : ℕ) : ℝ) + 1 := by ring
  rw [he, Real.Gamma_nat_eq_factorial]
