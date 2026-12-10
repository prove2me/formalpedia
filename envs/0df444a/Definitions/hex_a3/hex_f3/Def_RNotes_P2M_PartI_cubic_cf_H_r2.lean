-- Prove2me | Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
-- name    : RNotes_P2M_PartI_cubic_cf_H_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:34:58.721547+00:00
-- url     : https://prove2.me/theorems/a3f3bc0d-d4e0-5a3b-974b-f7db2125194b
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_H
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_H` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_H of the rnote repository at 702b352d.

import Definitions.hex_03.hex_7d.Def_RNotes_P2M_PartI_cubic_cf_ratio_r2
import Definitions.hex_2e.hex_da.Def_RNotes_P2M_PartI_cubic_cf_limit_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 2000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Lemma 58: the convergents tend to `H(r^3)`. -/
theorem corrected_convergent_tendsto_H (r : ℂ) (hr : ‖r‖ < 1) :
    Tendsto (fun n : ℕ => ch03Convergent (fun k : ℕ => (r^3)^k + (r^3)^(2*k)) n) atTop
      (𝓝 (RNotes.qPochhammerInfinity (r^3) (r^6) /
        (RNotes.qPochhammerInfinity (r^9) (r^18))^3)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hconst : (fun n : ℕ => ch03Convergent (fun k : ℕ => (0^3)^k + (0^3)^(2*k)) n)
        = fun _ : ℕ => 1 := by
      funext n
      rw [ch03Convergent_eq]
      have hN : ch03N (fun k : ℕ => (0^3)^k + (0^3)^(2*k)) n = 1 :=
        ch03N_eq_one_of_zero (fun k : ℕ => (0^3)^k + (0^3)^(2*k))
          (by norm_num) (by intro k; norm_num) n
      have hD : ch03D (fun k : ℕ => (0^3)^k + (0^3)^(2*k)) n = 1 :=
        ch03D_eq_one_of_zero (fun k : ℕ => (0^3)^k + (0^3)^(2*k))
          (by norm_num) (by intro k; norm_num) n
      rw [hN, hD]
      norm_num
    have hH0 : RNotes.qPochhammerInfinity (0^3) (0^6) /
        (RNotes.qPochhammerInfinity (0^9) (0^18))^3 = 1 := by
      simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    rw [hconst, hH0]
    exact tendsto_const_nhds
  · have hq0 : r^3 ≠ 0 := pow_ne_zero 3 hr0
    have hq1 : ‖r^3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
    have hN := numerator_limit_series (r^3) hq0 hq1
    have hD := denominator_limit_series (r^3) hq0 hq1
    have hDne := denominator_limit_ne_zero (r^3) hq0 hq1
    have hratio := total_division_ratio_tendsto hN hD hDne
    have hconv : Tendsto (fun n : ℕ => ch03Convergent (fun k : ℕ => (r^3)^k + (r^3)^(2*k)) n)
        atTop (𝓝 (S1 (r^3) / S0 (r^3))) := by
      have h := hratio.congr' (Eventually.of_forall (fun n => (ch03Convergent_eq _ n).symm))
      have hA : RNotes.qPochhammerInfinity (-(r^3)^2) ((r^3)^2) ≠ 0 :=
        fun h => hDne (by rw [h, zero_mul])
      have hS0 : S0 (r^3) ≠ 0 := fun h => hDne (by rw [h, mul_zero])
      have hval : S1 (r^3) / S0 (r^3) =
          RNotes.qPochhammerInfinity (-(r^3)^2) ((r^3)^2) * S1 (r^3) /
            (RNotes.qPochhammerInfinity (-(r^3)^2) ((r^3)^2) * S0 (r^3)) := by
        rw [div_eq_div_iff hS0 (mul_ne_zero hA hS0)]
        ring
      rw [hval]
      exact h
    have hS : S1 (r^3) / S0 (r^3) = RNotes.qPochhammerInfinity (r^3) (r^6) /
        (RNotes.qPochhammerInfinity (r^9) (r^18))^3 := by
      rw [S1_div_S0_simplify (r^3) hq0 hq1]
      have e1 : (r^3)^2 = r^6 := by ring
      have e2 : (r^3)^3 = r^9 := by ring
      have e3 : (r^3)^6 = r^18 := by ring
      rw [e1, e2, e3]
    rw [hS] at hconv
    exact hconv

end
end RamanujanLostNotebook.PartI


