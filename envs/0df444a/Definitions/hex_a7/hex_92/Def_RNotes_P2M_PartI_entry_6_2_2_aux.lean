-- Prove2me | Definitions.hex_a7.hex_92.Def_RNotes_P2M_PartI_entry_6_2_2_aux
-- name    : RNotes_P2M_PartI_entry_6_2_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:50:58.018607+00:00
-- url     : https://prove2.me/theorems/a7922c8a-884f-5db0-adff-c15fcc72ad0e
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_2_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_2_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_2_2_aux of the rnote repository at d8d674d3.

import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_e0.hex_d2.Def_RNotes_P2M_PartI_lemma_6_2_1_i
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for `entry_6_2_2` (symmetry of the normalized G series)

The strategy: expand `(−bq;q)_∞` by Euler and `∏(a + l q^k)` by the finite Cauchy
binomial theorem, obtaining the manifestly symmetric triple series

    P(a,b,l) = Σ_{i,j,m ≥ 0} a^i l^j b^m q^(j(j-1)/2) q^(tri(i+j+m)) / (Q_i Q_j Q_m),

then reindex by the involution `(i,j,m) ↦ (m,j,i)`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open Filter
open scoped BigOperators Topology

noncomputable section

private theorem m622_step (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = qPoch x q n * (1-x*q^n) := by
  simp only [qPoch, Finset.prod_range_succ]

private theorem m622_ne (x q : ℂ) (h : ∀ k : ℕ, 1-x*q^k ≠ 0) (n : ℕ) : qPoch x q n ≠ 0 := by
  unfold qPoch
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => h k)

private theorem m622_qne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : qPoch q q n ≠ 0 := by
  apply m622_ne
  intro k
  apply sub_ne_zero.mpr
  intro h
  have hh : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [pow_succ', ← h, norm_one] at hh
  exact (lt_irrefl 1) hh

private theorem m622_bne (b q : ℂ) (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    qPoch (-b*q) q n ≠ 0 := by
  apply m622_ne
  intro k
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem m622_one_sub_qpow_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1 - q^n ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hh : ‖q^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hn
  rw [← he, norm_one] at hh
  exact (lt_irrefl 1) hh

/-- Bridge between the upstream finite q-Pochhammer symbol and the platform one. -/
theorem m622_finiteQPoch_eq_qPoch (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q n = qPoch x q n := by
  rw [RNotes.finiteQPoch_eq_prod_range]
  rfl

/-- The triangular number `n(n+1)/2`. -/
theorem m622_tri_add (n m : ℕ) :
    (n+m)*(n+m+1)/2 = n*(n+1)/2 + m*(m+1)/2 + n*m := by
  have hn : 2 * (n*(n+1)/2) = n*(n+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hm : 2 * (m*(m+1)/2) = m*(m+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have hnm : 2 * ((n+m)*(n+m+1)/2) = (n+m)*(n+m+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (n+m))
  have hmain : (n+m)*(n+m+1) = n*(n+1) + m*(m+1) + 2*(n*m) := by ring
  omega

/-- Shift identity for the exponent `j(j-1)/2`. -/
theorem m622_tri_shift (j : ℕ) : (j+1)*((j+1)-1)/2 = j*(j-1)/2 + j := by
  cases j with
  | zero => norm_num
  | succ j =>
    rw [Nat.succ_sub_one, Nat.succ_sub_one]
    have h : (j+2)*(j+1) = (j+1)*j + 2*(j+1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

/-- The coefficient of the finite Cauchy binomial expansion. -/
def c622 (q l a : ℂ) (p : ℕ × ℕ) : ℂ :=
  a ^ p.1 * l ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2) / (qPoch q q p.1 * qPoch q q p.2)

/-- The symmetric triple-series summand. -/
def W622 (q l a b : ℂ) (x : (ℕ × ℕ) × ℕ) : ℂ :=
  c622 q l a x.1 * b ^ x.2 / qPoch q q x.2 *
    q ^ ((x.1.1 + x.1.2 + x.2) * (x.1.1 + x.1.2 + x.2 + 1) / 2)

/-- First recurrence of `c622`. -/
theorem m622_c_step1 (q l a : ℂ) (hq : ‖q‖ < 1) (i j : ℕ) :
    (1 - q^(i+1)) * c622 q l a (i+1, j) = a * c622 q l a (i, j) := by
  unfold c622
  rw [m622_step q q i, show q*q^i = q^(i+1) by rw [pow_succ'],
    show a^(i+1) = a * a^i by rw [pow_succ']]
  field_simp [m622_qne q hq i, m622_qne q hq j,
    m622_one_sub_qpow_ne q hq (i+1) (by omega)]

/-- Second recurrence of `c622`. -/
theorem m622_c_step2 (q l a : ℂ) (hq : ‖q‖ < 1) (i j : ℕ) :
    (1 - q^(j+1)) * c622 q l a (i, j+1) = l * q^j * c622 q l a (i, j) := by
  have hqf : 1 - q^j * q ≠ 0 := by
    rw [← pow_succ]
    exact m622_one_sub_qpow_ne q hq (j+1) (by omega)
  unfold c622
  rw [m622_step q q j, show l^(j+1) = l * l^j by rw [pow_succ']]
  rw [m622_tri_shift]
  rw [show q^(j*(j-1)/2 + j) = q^(j*(j-1)/2) * q^j by rw [pow_add]]
  field_simp [m622_qne q hq i, m622_qne q hq j, hqf]
  ring_nf

/-- Finite Cauchy binomial theorem: `∏_{k<n}(a + l q^k) = Q_n · Σ_{i+j=n} c(i,j)`. -/
theorem m622_cauchy (q l a : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∏ k ∈ Finset.range n, (a + l * q ^ k)) =
      qPoch q q n * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p := by
  induction n with
  | zero => simp [c622, qPoch]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, m622_step q q n,
      show q*q^n = q^(n+1) by rw [pow_succ']]
    have hmain : (a + l*q^n) * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p)
        = (1 - q^(n+1)) * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), c622 q l a p) := by
      have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1),
          (1 - q^(n+1)) * c622 q l a p =
            (1 - q^p.1) * c622 q l a p + q^p.1 * ((1 - q^p.2) * c622 q l a p) := by
        intro p hp
        have hp' : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hq' : q^p.1 * q^p.2 = q^(n+1) := by rw [← pow_add, hp']
        rw [← hq']
        ring
      have hfirst : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), (1 - q^p.1) * c622 q l a p)
          = a * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp only [pow_zero, sub_self, zero_mul, zero_add]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        exact m622_c_step1 q l a hq p.1 p.2
      have hsecond : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1),
            q^p.1 * ((1 - q^p.2) * c622 q l a p))
          = l * q^n * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp only [pow_zero, sub_self, zero_mul, zero_add, mul_zero]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [m622_c_step2 q l a hq p.1 p.2, ← hp']
        ring
      calc (a + l*q^n) * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p)
          = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), (1 - q^p.1) * c622 q l a p)
            + (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1),
                q^p.1 * ((1 - q^p.2) * c622 q l a p)) := by
            rw [hfirst, hsecond]; ring
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), (1 - q^(n+1)) * c622 q l a p := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun p hp => (hsplit p hp).symm)
        _ = (1 - q^(n+1)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), c622 q l a p := by
            rw [Finset.mul_sum]
    calc (qPoch q q n * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p) * (a + l*q^n)
        = qPoch q q n * ((a + l*q^n) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p) := by ring
      _ = qPoch q q n * ((1 - q^(n+1)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), c622 q l a p) := by rw [hmain]
      _ = qPoch q q n * (1 - q^(n+1)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), c622 q l a p := by ring

/-- Euler's expansion term at `−b q^n`. -/
theorem m622_eTerm_shift (b q : ℂ) (n m : ℕ) :
    eTerm q (-b*q^n) m =
      b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m := by
  unfold eTerm
  rw [m622_finiteQPoch_eq_qPoch]
  congr 1
  have h1 : (-b*q^n)^m = (-1:ℂ)^m * b^m * (q^n)^m := by
    rw [show -b*q^n = (-1:ℂ) * (b*q^n) by ring, mul_pow, mul_pow]
    ring
  have h2 : (q^n)^m = q^(n*m) := by rw [← pow_mul]
  have h3 : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by
    rw [← mul_pow]; simp
  calc (-1:ℂ)^m * q^(m*(m+1)/2) * (-b*q^n)^m
      = (-1:ℂ)^m * q^(m*(m+1)/2) * ((-1:ℂ)^m * b^m * (q^n)^m) := by rw [h1]
    _ = ((-1:ℂ)^m * (-1:ℂ)^m) * (q^(m*(m+1)/2) * b^m * (q^n)^m) := by ring
    _ = q^(m*(m+1)/2) * b^m * q^(n*m) := by rw [h3, h2]; ring
    _ = b^m * q^(m*(m+1)/2 + n*m) := by rw [pow_add]; ring

/-- Shifted Euler expansion: `(−bq;q)_∞ = (−bq;q)_n · Σ_m b^m q^(tri m + n m)/Q_m`. -/
theorem m622_euler (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochInf (-b*q) q =
      qPoch (-b*q) q n * ∑' m, b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m := by
  change qPochhammerInfinity (-b*q) q = _
  rw [qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq n]
  have hqpow : (-b*q)*q^n = (-b*q^n)*q := by ring
  rw [hqpow, ← eSeries_eq q (-b*q^n) hq]
  rw [m622_finiteQPoch_eq_qPoch]
  unfold eSeries
  congr 1
  apply tsum_congr
  intro m
  exact m622_eTerm_shift b q n m

/-- Summability of the shifted Euler series. -/
theorem m622_euler_summable (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Summable (fun m => b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m) := by
  have h := summable_eTerm q (-b*q^n) hq
  exact h.congr (fun m => m622_eTerm_shift b q n m)

/-- Per-term identification of the triple series. -/
theorem m622_W_eq (q l a b : ℂ) (hq : ‖q‖ < 1) (p : ℕ × ℕ) (m n : ℕ)
    (hp : p.1 + p.2 = n) :
    (b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m) * (c622 q l a p * q^(n*(n+1)/2))
      = W622 q l a b (p, m) := by
  subst n
  unfold W622 c622
  have htri : m * (m + 1) / 2 + (p.1 + p.2) * m + (p.1 + p.2) * ((p.1 + p.2) + 1) / 2
      = (p.1 + p.2 + m) * ((p.1 + p.2 + m) + 1) / 2 := by
    have h := m622_tri_add m (p.1 + p.2)
    have hcomm : m + (p.1 + p.2) = p.1 + p.2 + m := by omega
    rw [hcomm, mul_comm m (p.1 + p.2)] at h
    omega
  have hAC : q ^ (m * (m + 1) / 2 + (p.1 + p.2) * m) *
      q ^ ((p.1 + p.2) * ((p.1 + p.2) + 1) / 2)
      = q ^ ((p.1 + p.2 + m) * ((p.1 + p.2 + m) + 1) / 2) := by
    rw [← pow_add, htri]
  calc (b ^ m * q ^ (m * (m + 1) / 2 + (p.1 + p.2) * m) / qPoch q q m) *
        (a ^ p.1 * l ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2) /
          (qPoch q q p.1 * qPoch q q p.2) * q ^ ((p.1 + p.2) * ((p.1 + p.2) + 1) / 2))
      = a ^ p.1 * l ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2) /
          (qPoch q q p.1 * qPoch q q p.2) * b ^ m / qPoch q q m *
          (q ^ (m * (m + 1) / 2 + (p.1 + p.2) * m) *
            q ^ ((p.1 + p.2) * ((p.1 + p.2) + 1) / 2)) := by ring
    _ = a ^ p.1 * l ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2) /
          (qPoch q q p.1 * qPoch q q p.2) * b ^ m / qPoch q q m *
          q ^ ((p.1 + p.2 + m) * ((p.1 + p.2 + m) + 1) / 2) := by rw [hAC]

/-- One row of the triple series equals `qPochInf · ch6Term`. -/
theorem m622_row (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (n : ℕ) :
    qPochInf (-b*q) q * ch6Term a b l q n =
      ∑' m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, W622 q l a b (p, m) := by
  have hF1 := m622_cauchy q l a hq n
  have hF2 := m622_euler b q hq n
  have hQ : qPoch q q n ≠ 0 := m622_qne q hq n
  have hB : qPoch (-b*q) q n ≠ 0 := m622_bne b q hb n
  unfold ch6Term
  rw [hF1, hF2]
  have hcancel : (qPoch (-b*q) q n *
        (∑' m, b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m)) *
      ((qPoch q q n * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p))
          * q^(n*(n+1)/2) / (qPoch q q n * qPoch (-b*q) q n))
      = (∑' m, b^m * q^(m*(m+1)/2 + n*m) / qPoch q q m) *
        ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c622 q l a p) * q^(n*(n+1)/2)) := by
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero hQ hB)]
    ring
  rw [hcancel, ← tsum_mul_right]
  apply tsum_congr
  intro m
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact m622_W_eq q l a b hq p m n (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)

/-- Absolute summability of the triple series. -/
theorem m622_summable_norm (a b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun x : (ℕ × ℕ) × ℕ => ‖W622 q l a b x‖) := by
  obtain ⟨C, hC0, hC⟩ := inv_bound q hq
  set ρ : ℝ := ‖q‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg q
  have hρ1 : ρ ≤ 1 := le_of_lt hq
  let g1 : ℕ → ℝ := fun i => ‖a‖^i * ρ^(i*(i+1)/2)
  let g2 : ℕ → ℝ := fun j => ‖l‖^j * ρ^(j*(j+1)/2)
  let g3 : ℕ → ℝ := fun m => ‖b‖^m * ρ^(m*(m+1)/2)
  have hg1 : Summable g1 := summable_tri ‖a‖ q (norm_nonneg _) hq
  have hg2 : Summable g2 := summable_tri ‖l‖ q (norm_nonneg _) hq
  have hg3 : Summable g3 := summable_tri ‖b‖ q (norm_nonneg _) hq
  have hg12 : Summable (fun p : ℕ × ℕ => g1 p.1 * g2 p.2) :=
    hg1.mul_of_nonneg hg2 (fun i => by positivity) (fun j => by positivity)
  have hg123 : Summable (fun x : (ℕ × ℕ) × ℕ => (g1 x.1.1 * g2 x.1.2) * g3 x.2) :=
    hg12.mul_of_nonneg hg3 (fun p => by positivity) (fun m => by positivity)
  have hM : Summable (fun x : (ℕ × ℕ) × ℕ =>
      C^3 * ((g1 x.1.1 * g2 x.1.2) * g3 x.2)) :=
    hg123.mul_left (C^3)
  have hbound : ∀ x : (ℕ × ℕ) × ℕ,
      ‖W622 q l a b x‖ ≤ C^3 * ((g1 x.1.1 * g2 x.1.2) * g3 x.2) := by
    rintro ⟨⟨i,j⟩,m⟩
    have hQi : 0 < ‖qPoch q q i‖ := norm_pos_iff.mpr (m622_qne q hq i)
    have hQj : 0 < ‖qPoch q q j‖ := norm_pos_iff.mpr (m622_qne q hq j)
    have hQm : 0 < ‖qPoch q q m‖ := norm_pos_iff.mpr (m622_qne q hq m)
    have hCi : 1 / ‖qPoch q q i‖ ≤ C := by
      have := hC i
      rw [m622_finiteQPoch_eq_qPoch, norm_inv] at this
      rw [one_div]; exact this
    have hCj : 1 / ‖qPoch q q j‖ ≤ C := by
      have := hC j
      rw [m622_finiteQPoch_eq_qPoch, norm_inv] at this
      rw [one_div]; exact this
    have hCm : 1 / ‖qPoch q q m‖ ≤ C := by
      have := hC m
      rw [m622_finiteQPoch_eq_qPoch, norm_inv] at this
      rw [one_div]; exact this
    have hp : ρ^(j*(j-1)/2) ≤ 1 := pow_le_one₀ hρ0 hρ1
    have htri : i*(i+1)/2 + j*(j+1)/2 + m*(m+1)/2 ≤ (i+j+m)*(i+j+m+1)/2 := by
      have h1 := m622_tri_add i (j+m)
      have h2 := m622_tri_add j m
      rw [show i + (j + m) = i + j + m by omega] at h1
      omega
    have hr : ρ^((i+j+m)*(i+j+m+1)/2) ≤
        ρ^(i*(i+1)/2) * ρ^(j*(j+1)/2) * ρ^(m*(m+1)/2) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hρ0 hρ1 htri
    unfold W622 c622 g1 g2 g3
    simp only [norm_mul, norm_div, norm_pow]
    rw [← hρ]
    -- real inequality
    have hfrac : ‖a‖^i * ‖l‖^j * ρ^(j*(j-1)/2) / (‖qPoch q q i‖ * ‖qPoch q q j‖) *
          ‖b‖^m / ‖qPoch q q m‖ * ρ^((i+j+m)*(i+j+m+1)/2)
        = (‖a‖^i * ‖l‖^j * ‖b‖^m) *
            (ρ^(j*(j-1)/2) * ρ^((i+j+m)*(i+j+m+1)/2)) *
            (1 / (‖qPoch q q i‖ * ‖qPoch q q j‖ * ‖qPoch q q m‖)) := by
      field_simp [ne_of_gt hQi, ne_of_gt hQj, ne_of_gt hQm]
    rw [hfrac]
    have hprod : 1 / (‖qPoch q q i‖ * ‖qPoch q q j‖ * ‖qPoch q q m‖) ≤ C^3 := by
      have h1 : 1 / (‖qPoch q q i‖ * ‖qPoch q q j‖ * ‖qPoch q q m‖)
          = (1/‖qPoch q q i‖) * (1/‖qPoch q q j‖) * (1/‖qPoch q q m‖) := by
        field_simp [ne_of_gt hQi, ne_of_gt hQj, ne_of_gt hQm]
      rw [h1]
      have h12 : (1/‖qPoch q q i‖) * (1/‖qPoch q q j‖) ≤ C * C :=
        mul_le_mul hCi hCj (by positivity) hC0
      have h123 : (1/‖qPoch q q i‖) * (1/‖qPoch q q j‖) * (1/‖qPoch q q m‖) ≤ C * C * C :=
        mul_le_mul h12 hCm (by positivity) (by positivity)
      calc _ ≤ C * C * C := h123
        _ = C^3 := by ring
    have hpr : ρ^(j*(j-1)/2) * ρ^((i+j+m)*(i+j+m+1)/2) ≤
        ρ^(i*(i+1)/2) * ρ^(j*(j+1)/2) * ρ^(m*(m+1)/2) := by
      calc ρ^(j*(j-1)/2) * ρ^((i+j+m)*(i+j+m+1)/2)
          ≤ 1 * (ρ^(i*(i+1)/2) * ρ^(j*(j+1)/2) * ρ^(m*(m+1)/2)) :=
            mul_le_mul hp hr (by positivity) (by norm_num)
        _ = ρ^(i*(i+1)/2) * ρ^(j*(j+1)/2) * ρ^(m*(m+1)/2) := by ring
    have hAB : 0 ≤ ‖a‖^i * ‖l‖^j * ‖b‖^m := by positivity
    calc (‖a‖^i * ‖l‖^j * ‖b‖^m) *
          (ρ^(j*(j-1)/2) * ρ^((i+j+m)*(i+j+m+1)/2)) *
          (1 / (‖qPoch q q i‖ * ‖qPoch q q j‖ * ‖qPoch q q m‖))
        ≤ (‖a‖^i * ‖l‖^j * ‖b‖^m) *
            (ρ^(i*(i+1)/2) * ρ^(j*(j+1)/2) * ρ^(m*(m+1)/2)) * C^3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpr hAB) hprod (by positivity) (by positivity)
      _ = C^3 * (((‖a‖^i * ρ^(i*(i+1)/2)) * (‖l‖^j * ρ^(j*(j+1)/2))) *
            (‖b‖^m * ρ^(m*(m+1)/2))) := by ring
  exact Summable.of_nonneg_of_le (fun x => norm_nonneg _) hbound hM

/-- The triple series represents `ch6P`. -/
theorem m622_hasSum (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    HasSum (W622 q l a b) (ch6P a b l q) := by
  have hW : Summable (W622 q l a b) := (m622_summable_norm a b l q hq).of_norm
  have hΦ : Summable (fun p : ℕ × ℕ => ∑' m, W622 q l a b (p, m)) := hW.prod
  have hΦsigma : Summable (fun x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) =>
      (fun p : ℕ × ℕ => ∑' m, W622 q l a b (p, m)) x.2) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff
      (f := fun p : ℕ × ℕ => ∑' m, W622 q l a b (p, m))).mpr hΦ
  have hstep1 : (∑' x, W622 q l a b x) =
      ∑' p : ℕ × ℕ, ∑' m, W622 q l a b (p, m) := hW.tsum_prod
  have hstep2 : (∑' p : ℕ × ℕ, ∑' m, W622 q l a b (p, m)) =
      ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑' m, W622 q l a b (p, m) := by
    conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
      (fun p : ℕ × ℕ => ∑' m, W622 q l a b (p, m))]
    exact hΦsigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  have hstep3 : (∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑' m, W622 q l a b (p, m)) =
      ∑' n, ∑' m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, W622 q l a b (p, m) := by
    apply tsum_congr
    intro n
    exact (Summable.tsum_finsetSum (s := Finset.HasAntidiagonal.antidiagonal n)
      (f := fun p m => W622 q l a b (p, m))
      (fun p hp => hW.prod_factor p)).symm
  have hstep4 : (∑' n, ∑' m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, W622 q l a b (p, m)) =
      ∑' n, qPochInf (-b*q) q * ch6Term a b l q n := by
    apply tsum_congr
    intro n
    exact (m622_row a b l q hq hb n).symm
  have hstep5 : (∑' n, qPochInf (-b*q) q * ch6Term a b l q n) = ch6P a b l q := by
    rw [tsum_mul_left]
    rfl
  have hhs := hW.hasSum
  rw [hstep1, hstep2, hstep3, hstep4, hstep5] at hhs
  exact hhs

/-- The reindexing involution `(i,j,m) ↦ (m,j,i)`. -/
def σ622 : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ where
  toFun x := ((x.2, x.1.2), x.1.1)
  invFun x := ((x.2, x.1.2), x.1.1)
  left_inv x := by rcases x with ⟨⟨i,j⟩,m⟩; rfl
  right_inv x := by rcases x with ⟨⟨i,j⟩,m⟩; rfl

/-- Symmetry of the triple-series summand. -/
theorem m622_W_swap (q l a b : ℂ) :
    W622 q l b a = W622 q l a b ∘ σ622 := by
  funext x
  rcases x with ⟨⟨i,j⟩,m⟩
  show W622 q l b a ((i,j),m) = W622 q l a b ((m,j),i)
  simp only [W622, c622]
  rw [show m + j + i = i + j + m by omega]
  ring

/-- The symmetry of `ch6P`. -/
theorem m622_main (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0)
    (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term b a l q) ∧
    ch6P a b l q = ch6P b a l q := by
  refine ⟨(lemma_6_2_1_i a b l q hq hb).1, (lemma_6_2_1_i b a l q hq ha).1, ?_⟩
  have h1 := m622_hasSum a b l q hq hb
  have h2 := m622_hasSum b a l q hq ha
  rw [m622_W_swap] at h2
  exact h1.unique (σ622.hasSum_iff.1 h2)

end
end RamanujanLostNotebook.PartI


