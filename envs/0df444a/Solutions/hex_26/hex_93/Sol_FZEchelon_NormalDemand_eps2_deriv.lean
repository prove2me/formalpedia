-- Prove2me | solution 1 for FZEchelon.NormalDemand.eps2_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:02.731528+00:00
-- url     : https://prove2.me/submissions/2c9f4d3f-be8e-49f9-a13b-5b95f12327c7

import Mathlib
import Definitions.hex_d5.hex_30.Def_FZEchelon_NormalDemand_Model

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Topology
open FZEchelon.NormalDemand FZEchelon.NormalDemand.Data

-- Gaussian calculus adapted from accepted Prove2Me submission cbfca7b8-f53f-45ec-a715-25ff7080c003.
private lemma standard_pdf_fun : gaussianPDFReal 0 1
    = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
  funext y
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private theorem standard_pdf_derivative (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  change HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by norm_num)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [standard_pdf_fun]
  exact h2.congr_deriv (by ring)

theorem solution (D : Data) (hσ : 0 < D.σ) (hhd : 0 < D.hd)
    (hhr : 0 < D.hr) (hpr : 0 < D.pr)
    (hL : 1 ≤ D.L) (hx : ∀ x, D.R D.xstar ≤ D.R x) :
    ∀ x : ℝ, HasDerivAt D.eps2
      ((D.sd D.L) ^ (-2 : ℤ)
        * ((D.sd (D.l + 1) * D.nustar * stdNormalCDF D.nustar)
            * (stdNormalPDF (D.tau1 x) / D.sd D.L)
          - (x - D.mean (D.L + D.l + 1)) * D.eps2 x)) x := by
  intro x
  have hLpos : (0 : ℝ) < D.L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hsL : 0 < D.sd D.L := by
    exact mul_pos (Real.sqrt_pos.2 hLpos) hσ
  have hsl : 0 < D.sd (D.l + 1) := by
    apply mul_pos _ hσ
    apply Real.sqrt_pos.2
    positivity
  have hmean : D.mean (D.L + D.l + 1) = D.mean D.L + D.mean (D.l + 1) := by
    simp only [Data.mean, Nat.cast_add, Nat.cast_one]
    ring
  have htau : HasDerivAt D.tau1 (-1 / D.sd D.L) x := by
    change HasDerivAt (fun y : ℝ => -(y - (D.xstar + D.mean D.L)) / D.sd D.L)
      (-1 / D.sd D.L) x
    exact (((hasDerivAt_id x).sub_const (D.xstar + D.mean D.L)).neg.div_const (D.sd D.L))
  have hp := (standard_pdf_derivative (D.tau1 x)).comp x htau
  have he := (hp.const_mul (stdNormalCDF D.nustar)).div_const (D.sd D.L)
  apply he.congr_deriv
  simp only [Data.eps2, Data.tau1, Data.nustar, hmean, zpow_neg, zpow_ofNat]
  field_simp [ne_of_gt hsL, ne_of_gt hsl] <;> ring
