-- Prove2me | Definitions.hex_3f.hex_3b.Def_RNotes_P2M_PartI_entry_1_4_1_aux2
-- name    : RNotes_P2M_PartI_entry_1_4_1_aux2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:48:06.937257+00:00
-- url     : https://prove2.me/theorems/3f3ba004-1861-5f3a-8ffb-cf476ca252b0
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_aux2
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_aux2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_aux2 of the rnote repository at 91815bf1.

import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter Topology RNotes
open scoped BigOperators

/-!
# The beta version of the theta dissection

The alpha version in `entry_1_4_1_aux.lean` proves
`f(-ζ²,-ζ³x) = (1-ζ²)(D - α x N)` via the mod-5 split with parameters
λ = ζ⁴x, r = ζ².  The beta version
`f(-ζ,-ζ⁴x) = (1-ζ)(D - β x N)` is the same computation with
λ = ζ²x, r = ζ; the product evaluation uses `Qa` instead of `Qb`.
-/
namespace RamanujanLostNotebook.PartI

lemma Tterm_eq_beta (x : ℂ) (m : ℤ) :
    Entry_1_2_2_Probe.Tterm (zeta^2 * x) zeta m =
      ramanujanThetaTerm (-zeta) (-zeta^4 * x) m := by
  simp only [Entry_1_2_2_Probe.Tterm]
  rw [show -((zeta^2 * x) * zeta^2) = -zeta^4 * x by ring]

lemma Tterm_summable_beta (x : ℂ) (hx : ‖x‖ < 1) :
    Summable (Entry_1_2_2_Probe.Tterm (zeta^2 * x) zeta) := by
  have hprod : (-zeta) * (-zeta^4 * x) = x := by
    rw [show (-zeta) * (-zeta^4 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have hab : ‖(-zeta) * (-zeta^4 * x)‖ < 1 := by rw [hprod]; exact hx
  exact (thetaSummable_of_norm_mul_lt_one (-zeta) (-zeta^4 * x) hab).congr
    (fun n => (Tterm_eq_beta x n).symm)

lemma zeta_rel_beta : zeta^2 - zeta^4 = -beta * (1 - zeta) := by
  have hz2 : zeta^2 + zeta^3 = -beta := zeta_sum_23
  calc
    zeta^2 - zeta^4 = (zeta^2 + zeta^3) * (1 - zeta) := by ring
    _ = -beta * (1 - zeta) := by rw [hz2]

/-- Product evaluation for the beta dissection. -/
theorem theta_dissection_beta_prod (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ramanujanTheta (-zeta) (-zeta^4 * x) =
      (1 - zeta) * (ch1QuadraticProduct x alpha 1 1 * eulerFunction x) := by
  have hz0 : zeta ≠ 0 := by
    intro h
    have hpow := zeta_primitive.pow_eq_one
    rw [h] at hpow
    norm_num at hpow
  have hprodz : (-zeta) * (-zeta^4 * x) = x := by
    rw [show (-zeta) * (-zeta^4 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have ha : -zeta ≠ 0 := by
    rw [neg_ne_zero]
    exact hz0
  have hb : -zeta^4 * x ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hz0)) hx0
  have hab : ‖(-zeta) * (-zeta^4 * x)‖ < 1 := by rw [hprodz]; exact hx
  have hθ := ramanujanTheta_eq_thetaProduct (-zeta) (-zeta^4 * x) ha hb hab
  rw [hθ, ramanujanThetaProduct]
  simp only [neg_neg]
  rw [hprodz]
  rw [qPochhammerInfinity_mul_q (zeta) x hx]
  rw [Qa_eq x hx]
  simp only [eulerFunction]
  ring

/-- Step A (beta): the golden-ratio theta dissection, general base `x`. -/
theorem theta_dissection_beta_x (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ramanujanTheta (-(x^5)^2) (-(x^5)^3) - beta * x * ramanujanTheta (-(x^5)) (-(x^5)^4) =
    ch1QuadraticProduct x alpha 1 1 * eulerFunction x := by
  -- The five exponent identities for lambda = ζ²x, r = ζ.
  have e1 : (zeta^2 * x)^10 * zeta^35 = (x^5)^2 := by
    calc
      (zeta^2 * x)^10 * zeta^35 = zeta^55 * x^10 := by ring
      _ = x^10 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 55), one_mul]
      _ = (x^5)^2 := by ring
  have e2 : (zeta^2 * x)^15 * zeta^40 = (x^5)^3 := by
    calc
      (zeta^2 * x)^15 * zeta^40 = zeta^70 * x^15 := by ring
      _ = x^15 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 70), one_mul]
      _ = (x^5)^3 := by ring
  have e3 : (zeta^2 * x)^5 * zeta^10 = x^5 := by
    calc
      (zeta^2 * x)^5 * zeta^10 = zeta^20 * x^5 := by ring
      _ = x^5 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 20), one_mul]
  have e4 : (zeta^2 * x)^20 * zeta^65 = (x^5)^4 := by
    calc
      (zeta^2 * x)^20 * zeta^65 = zeta^105 * x^20 := by ring
      _ = x^20 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 105), one_mul]
      _ = (x^5)^4 := by ring
  have e5 : (zeta^2 * x)^25 * zeta^70 = (x^5)^5 := by
    calc
      (zeta^2 * x)^25 * zeta^70 = zeta^120 * x^25 := by ring
      _ = x^25 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 120), one_mul]
      _ = (x^5)^5 := by ring
  have e6 : (zeta^2 * x)^5 * zeta^20 = x^5 := by
    calc
      (zeta^2 * x)^5 * zeta^20 = zeta^30 * x^5 := by ring
      _ = x^5 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 30), one_mul]
  have e7 : (zeta^2 * x)^20 * zeta^55 = (x^5)^4 := by
    calc
      (zeta^2 * x)^20 * zeta^55 = zeta^95 * x^20 := by ring
      _ = x^20 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 95), one_mul]
      _ = (x^5)^4 := by ring
  have e8 : (zeta^2 * x)^10 * zeta^25 = (x^5)^2 := by
    calc
      (zeta^2 * x)^10 * zeta^25 = zeta^45 * x^10 := by ring
      _ = x^10 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 45), one_mul]
      _ = (x^5)^2 := by ring
  have e9 : (zeta^2 * x)^15 * zeta^50 = (x^5)^3 := by
    calc
      (zeta^2 * x)^15 * zeta^50 = zeta^80 * x^15 := by ring
      _ = x^15 := by rw [zeta_pow_eq_one_of_dvd (by norm_num : 5 ∣ 80), one_mul]
      _ = (x^5)^3 := by ring
  have c1 : (zeta^2 * x) * zeta^5 = zeta^2 * x := by
    calc
      (zeta^2 * x) * zeta^5 = zeta^7 * x := by ring
      _ = zeta^2 * x := by
        rw [show zeta^7 = zeta^2 from (zeta_pow_mod_five 7).trans (by norm_num)]
  have c2 : (zeta^2 * x)^3 * zeta^7 = zeta^3 * x^3 := by
    calc
      (zeta^2 * x)^3 * zeta^7 = zeta^13 * x^3 := by ring
      _ = zeta^3 * x^3 := by
        rw [show zeta^13 = zeta^3 from (zeta_pow_mod_five 13).trans (by norm_num)]
  -- The five class terms.
  have hP0 : ramanujanTheta (-( (zeta^2 * x)^10 * zeta^35 )) (-( (zeta^2 * x)^15 * zeta^40 )) =
      ramanujanTheta (-(x^5)^2) (-(x^5)^3) := by
    rw [e1, e2]
  have hP2 : ((zeta^2 * x) * zeta^5) *
      ramanujanTheta (-( (zeta^2 * x)^5 * zeta^10 )) (-( (zeta^2 * x)^20 * zeta^65 )) =
      zeta^2 * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
    rw [e3, e4, c1]
  have hQ2 : ((zeta^2 * x)^3 * zeta^7) *
      ramanujanTheta (-(zeta^5)) (-( (zeta^2 * x)^25 * zeta^70 )) = 0 := by
    rw [e5]
    have hx25 : ‖(x^5)^5‖ < 1 := by
      rw [norm_pow, norm_pow, ← pow_mul]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
    rw [zeta_primitive.pow_eq_one]
    rw [ramanujanTheta_neg_one (-((x^5)^5)) (by simpa [norm_neg] using hx25)]
    ring
  have hQ1 : (-((zeta^2 * x) * zeta^2)) *
      ramanujanTheta (-( (zeta^2 * x)^5 * zeta^20 )) (-( (zeta^2 * x)^20 * zeta^55 )) =
      -(zeta^4 * x) * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
    rw [e6, e7]
    rw [show (zeta^2 * x) * zeta^2 = zeta^4 * x by ring]
  have hA : (-zeta) *
      ramanujanTheta (-( (zeta^2 * x)^10 * zeta^25 )) (-( (zeta^2 * x)^15 * zeta^50 )) =
      -zeta * ramanujanTheta (-(x^5)^2) (-(x^5)^3) := by
    rw [e8, e9]
  -- The master identity.
  have hmaster0 := Entry_1_2_2_Probe.Tterm_dissection (zeta^2 * x) zeta (Tterm_summable_beta x hx)
  have hLHS : ramanujanTheta (-zeta) (-((zeta^2 * x) * zeta^2)) =
      ramanujanTheta (-zeta) (-zeta^4 * x) := by
    rw [show -((zeta^2 * x) * zeta^2) = -zeta^4 * x by ring]
  rw [hLHS] at hmaster0
  have hmaster : ramanujanTheta (-zeta) (-zeta^4 * x) =
      (1 - zeta) * ramanujanTheta (-(x^5)^2) (-(x^5)^3) +
        (zeta^2 - zeta^4) * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
    rw [hmaster0, hP0, hP2, hQ2, hQ1, hA]
    ring
  have hprod : ramanujanTheta (-zeta) (-zeta^4 * x) =
      (1 - zeta) * (ch1QuadraticProduct x alpha 1 1 * eulerFunction x) :=
    theta_dissection_beta_prod x hx hx0
  have hne : (1 - zeta) ≠ 0 := by
    rw [sub_ne_zero]
    exact (zeta_primitive.ne_one (by norm_num)).symm
  have h1 : ramanujanTheta (-zeta) (-zeta^4 * x) =
      (1 - zeta) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
        beta * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) := by
    rw [hmaster, zeta_rel_beta]
    ring
  have h2 : (1 - zeta) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
        beta * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) =
      (1 - zeta) * (ch1QuadraticProduct x alpha 1 1 * eulerFunction x) := by
    rw [← h1, hprod]
  exact mul_left_cancel₀ hne h2

/-- Step A (beta): the golden-ratio theta dissection. -/
theorem theta_dissection_beta (t : ℂ) (ht : t.re < 0) :
    ramanujanTheta (-((Complex.exp t)^2)) (-((Complex.exp t)^3)) -
      beta * Complex.exp (t/5) * ramanujanTheta (-(Complex.exp t)) (-((Complex.exp t)^4)) =
    ch1QuadraticProduct (Complex.exp (t/5)) alpha 1 1 * eulerFunction (Complex.exp (t/5)) := by
  set x : ℂ := Complex.exp (t/5) with hxdef
  have hx : ‖x‖ < 1 := by
    rw [hxdef, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hq : x^5 = Complex.exp t := by
    rw [hxdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hx0 : x ≠ 0 := by
    rw [hxdef]
    exact Complex.exp_ne_zero _
  have h := theta_dissection_beta_x x hx hx0
  rw [hq] at h
  rw [hxdef] at h
  exact h

end RamanujanLostNotebook.PartI


