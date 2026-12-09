-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T10:41:07.945298+00:00
-- url     : https://prove2.me/submissions/ca867db4-5902-4209-9ba1-fd6e58fd542c

import Definitions.hex_18.hex_69.Def_RNotes_PartI_Chapter14_Entry_14_3_5_d2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_03.hex_da.Def_RNotes_PartI_Chapter14_Entry_14_3_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_2_6`

Title: Rational-term expansion of the cubic eta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.6, p. 313, eq. (14.2.13).
Follows from: `RNotes.PartI.Chapter14.Entry_14_3_5.character_lambert_grouped` plus the closed-form
power series of `R(x) = (x - x^2 - 6x^3 - x^4 + x^5)/(1+x+x^2)^3` and a double-sum swap.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

/-- The rational function whose power series has coefficients `chi_3(k) k^2`. -/
noncomputable def Rfun (x : ℂ) : ℂ :=
  (x - x^2 - 6*x^3 - x^4 + x^5)/(1 + x + x^2)^3

/-- The closed form `sum j^2 y^j = y(1+y)/(1-y)^3`. -/
private theorem hasSum_sq_mul_geometric (y : ℂ) (hy : ‖y‖ < 1) :
    HasSum (fun j : ℕ => (j:ℂ)^2 * y^j) (y*(1+y)/(1-y)^3) := by
  have hA := hasSum_choose_mul_geometric_of_norm_lt_one 2 hy
  have hB := hasSum_coe_mul_geometric_of_norm_lt_one hy
  have hC := hasSum_geometric_of_norm_lt_one hy
  have h : HasSum (fun n : ℕ =>
      2 * (((n+2).choose 2 : ℂ) * y^n) - 3 * ((n:ℂ) * y^n) - 2 * (y^n))
      (2 * (1/(1-y)^3) - 3 * (y/(1-y)^2) - 2 * (1-y)⁻¹) :=
    ((hA.mul_left 2).sub (hB.mul_left 3)).sub (hC.mul_left 2)
  convert h using 1
  · ext n
    have hc := Nat.cast_choose_two (K := ℂ) (n+2)
    push_cast at hc
    rw [hc]
    ring
  · field_simp
    ring

/-- L1: closed form of the power series `sum (3j+1)^2 x^(3j+1) - (3j+2)^2 x^(3j+2)`. -/
theorem Rfun_hasSum (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ => ((3*j+1 : ℕ) : ℂ)^2 * x^(3*j+1) -
      ((3*j+2 : ℕ) : ℂ)^2 * x^(3*j+2)) (Rfun x) := by
  have hy : ‖x^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by decide)
  have h2 := hasSum_sq_mul_geometric (x^3) hy
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hy
  have h0 := hasSum_geometric_of_norm_lt_one hy
  have hsum : HasSum (fun j : ℕ =>
      (9*x) * ((j:ℂ)^2 * (x^3)^j) - (9*x^2) * ((j:ℂ)^2 * (x^3)^j) +
      (6*x) * ((j:ℂ) * (x^3)^j) - (12*x^2) * ((j:ℂ) * (x^3)^j) +
      x * ((x^3)^j) - (4*x^2) * ((x^3)^j))
      ((9*x) * (x^3*(1+x^3)/(1-x^3)^3) - (9*x^2) * (x^3*(1+x^3)/(1-x^3)^3) +
       (6*x) * (x^3/(1-x^3)^2) - (12*x^2) * (x^3/(1-x^3)^2) +
       x * (1-x^3)⁻¹ - (4*x^2) * (1-x^3)⁻¹) := by
    have a1 := h2.mul_left (9*x)
    have a2 := h2.mul_left (9*x^2)
    have a3 := h1.mul_left (6*x)
    have a4 := h1.mul_left (12*x^2)
    have a5 := h0.mul_left x
    have a6 := h0.mul_left (4*x^2)
    exact (((((a1.sub a2).add a3).sub a4).add a5).sub a6)
  convert hsum using 1
  · ext j
    have hp1 : x^(3*j+1) = (x^3)^j * x := by rw [pow_add, pow_mul, pow_one]
    have hp2 : x^(3*j+2) = (x^3)^j * x^2 := by rw [pow_add, pow_mul]
    rw [hp1, hp2]
    push_cast
    ring
  · have hx3 : 1 - x^3 ≠ 0 := by
      intro h
      have h1 : x^3 = 1 := by
        rw [sub_eq_zero] at h
        exact h.symm
      have h2 : ‖x^3‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖x‖^3 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by decide)
      rw [h2] at h3
      exact lt_irrefl 1 h3
    have hxden : 1 + x + x^2 ≠ 0 := by
      intro h
      have hprod : (x - 1) * (1 + x + x^2) = x^3 - 1 := by ring
      rw [h, mul_zero] at hprod
      have h1 : x^3 = 1 := sub_eq_zero.mp hprod.symm
      have h2 : ‖x^3‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖x‖^3 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by decide)
      rw [h2] at h3
      exact lt_irrefl 1 h3
    unfold Rfun
    field_simp [hx3, hxden]
    ring

/-- L2: absolute summability of the double sequence. -/
theorem Rfun_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ =>
      ((3*p.2+1 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+1) -
      ((3*p.2+2 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+2)) := by
  let r : ℝ := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hr1 : r < 1 := hq
  have hs1 : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr0 hr1
  have hr3 : ‖(r^3 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 3)]
    exact pow_lt_one₀ hr0 hr1 (by decide)
  have h2 : Summable (fun j : ℕ => (j:ℝ)^2 * (r^3)^j) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr3
  have h1 : Summable (fun j : ℕ => (j:ℝ) * (r^3)^j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr3
  have h0 : Summable (fun j : ℕ => (r^3)^j) :=
    summable_geometric_of_norm_lt_one hr3
  have h2' : Summable (fun j : ℕ => (j:ℝ)^2 * r^(3*j)) := by
    simpa only [pow_mul] using h2
  have h1' : Summable (fun j : ℕ => (j:ℝ) * r^(3*j)) := by
    simpa only [pow_mul] using h1
  have h0' : Summable (fun j : ℕ => r^(3*j)) := by
    simpa only [pow_mul] using h0
  have hs2 : Summable (fun j : ℕ => (3*j+2 : ℝ)^2 * r^(3*j)) := by
    have e : (fun j : ℕ => (3*j+2 : ℝ)^2 * r^(3*j))
        = fun j : ℕ => 9 * ((j:ℝ)^2 * r^(3*j)) + 12 * ((j:ℝ) * r^(3*j)) + 4 * (r^(3*j)) := by
      funext j
      push_cast
      ring
    rw [e]
    exact ((h2'.mul_left 9).add (h1'.mul_left 12)).add (h0'.mul_left 4)
  have hg : Summable (fun p : ℕ × ℕ => 2 * (3*p.2+2 : ℝ)^2 * r^p.1 * r^(3*p.2)) := by
    rw [summable_prod_of_nonneg (fun p => by positivity)]
    constructor
    · intro n
      have h := hs2.mul_left (2 * r^n)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    · have hout : (fun n : ℕ => ∑' j : ℕ, 2 * (3*j+2 : ℝ)^2 * r^n * r^(3*j))
          = fun n => 2 * r^n * (∑' j : ℕ, (3*j+2 : ℝ)^2 * r^(3*j)) := by
        funext n
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        ring
      rw [hout]
      have h := hs1.mul_left (2 * (∑' j : ℕ, (3*j+2 : ℝ)^2 * r^(3*j)))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  apply Summable.of_norm_bounded hg
  intro p
  have hp1 : r^((p.1+1)*(3*p.2+1)) ≤ r^p.1 * r^(3*p.2) := by
    calc r^((p.1+1)*(3*p.2+1)) ≤ r^(p.1+3*p.2) :=
          pow_le_pow_of_le_one hr0 hr1.le (by nlinarith [Nat.zero_le p.1, Nat.zero_le p.2])
      _ = r^p.1 * r^(3*p.2) := by rw [pow_add]
  have hp2 : r^((p.1+1)*(3*p.2+2)) ≤ r^p.1 * r^(3*p.2) := by
    calc r^((p.1+1)*(3*p.2+2)) ≤ r^(p.1+3*p.2) :=
          pow_le_pow_of_le_one hr0 hr1.le (by nlinarith [Nat.zero_le p.1, Nat.zero_le p.2])
      _ = r^p.1 * r^(3*p.2) := by rw [pow_add]
  have hnormA : ‖((3*p.2+1 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+1)‖
      = (3*p.2+1 : ℝ)^2 * r^((p.1+1)*(3*p.2+1)) := by
    rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast, ← pow_mul]
    push_cast
    rfl
  have hnormB : ‖((3*p.2+2 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+2)‖
      = (3*p.2+2 : ℝ)^2 * r^((p.1+1)*(3*p.2+2)) := by
    rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast, ← pow_mul]
    push_cast
    rfl
  calc
    ‖((3*p.2+1 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+1) -
        ((3*p.2+2 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+2)‖
      ≤ ‖((3*p.2+1 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+1)‖ +
        ‖((3*p.2+2 : ℕ) : ℂ)^2 * (q^(p.1+1))^(3*p.2+2)‖ := norm_sub_le _ _
    _ = (3*p.2+1 : ℝ)^2 * r^((p.1+1)*(3*p.2+1)) +
        (3*p.2+2 : ℝ)^2 * r^((p.1+1)*(3*p.2+2)) := by rw [hnormA, hnormB]
    _ ≤ (3*p.2+1 : ℝ)^2 * (r^p.1 * r^(3*p.2)) +
        (3*p.2+2 : ℝ)^2 * (r^p.1 * r^(3*p.2)) := by gcongr
    _ ≤ 2 * (3*p.2+2 : ℝ)^2 * r^p.1 * r^(3*p.2) := by
      have hnn : 0 ≤ r^p.1 * r^(3*p.2) := mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
      have hsq : ((3*p.2+1 : ℕ) : ℝ)^2 ≤ ((3*p.2+2 : ℕ) : ℝ)^2 := by
        push_cast
        have hp2n : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq hnn
      push_cast at hmul ⊢
      nlinarith [hmul]

/-- The `(n, j)`-term of the double sum. -/
private noncomputable def Rterm (q : ℂ) (n j : ℕ) : ℂ :=
  ((3*j+1 : ℕ) : ℂ)^2 * (q^(n+1))^(3*j+1) - ((3*j+2 : ℕ) : ℂ)^2 * (q^(n+1))^(3*j+2)

/-- The `j`-column sum of the double sum. -/
private noncomputable def Rcol (q : ℂ) (j : ℕ) : ℂ :=
  ((3*j+1 : ℕ) : ℂ)^2 * q^(3*j+1) / (1 - q^(3*j+1)) -
    ((3*j+2 : ℕ) : ℂ)^2 * q^(3*j+2) / (1 - q^(3*j+2))

/-- L3: the double sum, summed in the two orders. -/
theorem Rfun_series (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => Rfun (q^(n+1)))
      (∑' j : ℕ, (((3*j+1 : ℕ) : ℂ)^2 * q^(3*j+1) / (1 - q^(3*j+1)) -
        ((3*j+2 : ℕ) : ℂ)^2 * q^(3*j+2) / (1 - q^(3*j+2)))) := by
  -- Column sums: for fixed `j`, the inner sum over `n` is geometric.
  have hcol : ∀ j : ℕ, HasSum (fun n => Rterm q n j) (Rcol q j) := by
    intro j
    have hq1 : ‖q^(3*j+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
    have hq2 : ‖q^(3*j+2)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
    have hs1 : HasSum (fun n : ℕ => (q^(3*j+1))^(n+1)) (q^(3*j+1) / (1 - q^(3*j+1))) := by
      have h1 := (hasSum_geometric_of_norm_lt_one hq1).mul_left (q^(3*j+1))
      have hfun : (fun n : ℕ => (q^(3*j+1))^(n+1))
          = (fun i : ℕ => q^(3*j+1) * (q^(3*j+1))^i) := by
        funext n; rw [pow_succ]; ring
      rw [hfun]
      simpa only [div_eq_mul_inv] using h1
    have hs2 : HasSum (fun n : ℕ => (q^(3*j+2))^(n+1)) (q^(3*j+2) / (1 - q^(3*j+2))) := by
      have h1 := (hasSum_geometric_of_norm_lt_one hq2).mul_left (q^(3*j+2))
      have hfun : (fun n : ℕ => (q^(3*j+2))^(n+1))
          = (fun i : ℕ => q^(3*j+2) * (q^(3*j+2))^i) := by
        funext n; rw [pow_succ]; ring
      rw [hfun]
      simpa only [div_eq_mul_inv] using h1
    have hA := hs1.mul_left (((3*j+1 : ℕ) : ℂ)^2)
    have hB := hs2.mul_left (((3*j+2 : ℕ) : ℂ)^2)
    have hsub := hA.sub hB
    have hp1 : ∀ n : ℕ, (q^(n+1))^(3*j+1) = (q^(3*j+1))^(n+1) := by
      intro n
      calc (q^(n+1))^(3*j+1) = q^((n+1)*(3*j+1)) := by rw [← pow_mul]
        _ = q^((3*j+1)*(n+1)) := by rw [Nat.mul_comm]
        _ = (q^(3*j+1))^(n+1) := by rw [pow_mul]
    have hp2 : ∀ n : ℕ, (q^(n+1))^(3*j+2) = (q^(3*j+2))^(n+1) := by
      intro n
      calc (q^(n+1))^(3*j+2) = q^((n+1)*(3*j+2)) := by rw [← pow_mul]
        _ = q^((3*j+2)*(n+1)) := by rw [Nat.mul_comm]
        _ = (q^(3*j+2))^(n+1) := by rw [pow_mul]
    have hfun2 : (fun n : ℕ => Rterm q n j)
        = (fun n : ℕ => ((3*j+1 : ℕ) : ℂ)^2 * (q^(3*j+1))^(n+1)
            - ((3*j+2 : ℕ) : ℂ)^2 * (q^(3*j+2))^(n+1)) := by
      funext n
      simp only [Rterm, hp1 n, hp2 n]
    have hv2 : Rcol q j = ((3*j+1 : ℕ) : ℂ)^2 * (q^(3*j+1) / (1 - q^(3*j+1)))
        - ((3*j+2 : ℕ) : ℂ)^2 * (q^(3*j+2) / (1 - q^(3*j+2))) := by
      simp only [Rcol]
      ring_nf
    rw [hfun2, hv2]
    exact hsub
  -- Row sums: for fixed `n`, the inner sum over `j` is `Rfun (q^(n+1))`.
  have hrow : ∀ n : ℕ, HasSum (fun j => Rterm q n j) (Rfun (q^(n+1))) := by
    intro n
    have hn : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
    simpa only [Rterm] using Rfun_hasSum (q^(n+1)) hn
  have hL2 : Summable (fun p : ℕ × ℕ => Rterm q p.1 p.2) := by
    simpa only [Rterm] using Rfun_summable q hq
  have hL2' : Summable (fun p : ℕ × ℕ => Rterm q p.2 p.1) := hL2.prod_symm
  have hg : Summable (fun j : ℕ => Rcol q j) :=
    hL2'.prod.congr (fun j => (hcol j).tsum_eq)
  have hL2'' : Summable (fun p : Σ j : ℕ, ℕ => Rterm q p.2 p.1) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hL2'
  have hsigma : HasSum (fun p : Σ j : ℕ, ℕ => Rterm q p.2 p.1) (∑' j : ℕ, Rcol q j) :=
    HasSum.sigma_of_hasSum hg.hasSum hcol hL2''
  have hdouble' : HasSum (fun p : ℕ × ℕ => Rterm q p.2 p.1) (∑' j : ℕ, Rcol q j) :=
    (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp hsigma
  have hdouble : HasSum (fun p : ℕ × ℕ => Rterm q p.1 p.2) (∑' j : ℕ, Rcol q j) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hdouble'
  have hmain := HasSum.prod_fiberwise hdouble hrow
  simpa only [Rcol] using hmain

/-- L4: `Rfun (q^(n+1))` is the target summand. -/
theorem Rfun_target (q : ℂ) (n : ℕ) :
    Rfun (q^(n+1)) =
      (q ^ (n + 1) - q ^ (2 * (n + 1)) - 6 * q ^ (3 * (n + 1)) -
        q ^ (4 * (n + 1)) + q ^ (5 * (n + 1))) /
      (1 + q ^ (n + 1) + q ^ (2 * (n + 1))) ^ 3 := by
  unfold Rfun
  have h2 : (q^(n+1))^2 = q^(2*(n+1)) := by
    rw [← pow_mul, Nat.mul_comm (n+1) 2]
  have h3 : (q^(n+1))^3 = q^(3*(n+1)) := by
    rw [← pow_mul, Nat.mul_comm (n+1) 3]
  have h4 : (q^(n+1))^4 = q^(4*(n+1)) := by
    rw [← pow_mul, Nat.mul_comm (n+1) 4]
  have h5 : (q^(n+1))^5 = q^(5*(n+1)) := by
    rw [← pow_mul, Nat.mul_comm (n+1) 5]
  rw [h2, h3, h4, h5]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 3) ≠ 0 ∧
    HasSum (fun n : ℕ => (q ^ (n + 1) - q ^ (2 * (n + 1)) - 6 * q ^ (3 * (n + 1)) -
        q ^ (4 * (n + 1)) + q ^ (5 * (n + 1))) /
      (1 + q ^ (n + 1) + q ^ (2 * (n + 1))) ^ 3) ((1 - eulerF q ^ 9 / eulerF (q ^ 3) ^ 3) / 9) := by
  have he (z : ℂ) : eulerF z = RNotes.qPochhammerInfinity z z := by
    rfl
  have hcl := RNotes.PartI.Chapter14.Entry_14_3_5.character_lambert_grouped q hq
  constructor
  · simpa only [he] using hcl.1
  · have hR : HasSum (fun n : ℕ => Rfun (q^(n+1))) (∑' j : ℕ, Rcol q j) := by
      simpa only [Rcol] using Rfun_series q hq
    have hneg : HasSum (fun j : ℕ => Rcol q j)
        (-((RNotes.qPochhammerInfinity q q ^ 9 /
            RNotes.qPochhammerInfinity (q^3) (q^3) ^ 3 - 1) / 9)) := by
      have h := hcl.2.neg
      have hfun : (fun j : ℕ => Rcol q j)
          = (fun b : ℕ => -(↑(3*b+2 : ℕ) ^ 2 * q ^ (3*b+2) / (1 - q ^ (3*b+2)) -
              ↑(3*b+1 : ℕ) ^ 2 * q ^ (3*b+1) / (1 - q ^ (3*b+1)))) := by
        funext j
        simp only [Rcol]
        ring
      rw [hfun]
      exact h
    have hseries : HasSum (fun n : ℕ => Rfun (q^(n+1)))
        (-((RNotes.qPochhammerInfinity q q ^ 9 /
            RNotes.qPochhammerInfinity (q^3) (q^3) ^ 3 - 1) / 9)) := by
      rw [hneg.tsum_eq] at hR
      exact hR
    have htarget := hseries.congr_fun (fun n => (Rfun_target q n).symm)
    have hv : -((RNotes.qPochhammerInfinity q q ^ 9 /
          RNotes.qPochhammerInfinity (q^3) (q^3) ^ 3 - 1) / 9)
        = (1 - RNotes.qPochhammerInfinity q q ^ 9 /
            RNotes.qPochhammerInfinity (q^3) (q^3) ^ 3) / 9 := by
      ring
    rw [hv] at htarget
    simpa only [he] using htarget

