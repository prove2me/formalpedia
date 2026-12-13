-- Prove2me | solution 1 for ThreePrimes.poleB_eq_LSeries
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:04.353799+00:00
-- url     : https://prove2.me/submissions/7cd5c75d-b619-47c5-986d-17e9e7ccae4a

import Mathlib
import Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole

section
open Complex Filter Topology LSeries

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

theorem zetaG_of_ne {s : ℂ} (hs : s ≠ 1) : zetaG s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem zetaG_one : zetaG 1 = 1 := Function.update_self _ _ _

end ThreePrimes
end

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
theorem solution {s : ℂ} (hs : 1 < s.re) : poleB s = LSeries vmSub s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  -- the derivative of `G` at `s`
  have hev : zetaG =ᶠ[𝓝 s] fun w ↦ (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw using zetaG_of_ne hw
  have hderiv : deriv zetaG s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h : HasDerivAt (fun w ↦ (w - 1) * riemannZeta w)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    rw [h.deriv, one_mul]
  have hdslope : dslope zetaG 1 s = ((s - 1) * riemannZeta s - 1) / (s - 1) := by
    rw [dslope_of_ne _ hs1, slope_def_field, zetaG_of_ne hs1, zetaG_one]
  -- the L-series side
  have hsum1 : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum2 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.2 hs
  have hL : LSeries vmSub s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
    have : vmSub = (fun n ↦ (Λ n : ℂ)) - 1 := rfl
    rw [this, LSeries_sub hsum1 hsum2, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      LSeries_one_eq_riemannZeta hs]
  rw [hL, poleB, hderiv, hdslope, zetaG_of_ne hs1]
  field_simp
  ring
