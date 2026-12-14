-- Prove2me | Definitions.hex_00.hex_fd.Def_RNotes_P2M_PartI_example_13_7_z2_aux
-- name    : RNotes_P2M_PartI_example_13_7_z2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:00.893395+00:00
-- url     : https://prove2.me/theorems/00fd6d7c-cd77-5c2d-bb15-986378c52887
-- title:
--   Lost Notebook formalization support module P2M.PartI.example_13_7_z2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.example_13_7_z2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.example_13_7_z2_aux of the rnote repository at d8d674d3.

import Definitions.hex_00.hex_29.Def_RNotes_P2M_PartI_theorem_13_6_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter Set
open scoped BigOperators Topology

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- `e(j) = (j-i)(j-i+1)`, computed in `ℤ` and then converted to `ℕ`. -/
def e137 (i j : ℕ) : ℕ := (((j : ℤ) - i) * ((j : ℤ) - i + 1)).toNat

/-- `D_j = ∏_{h=1}^j (1-q^h)`. -/
def D137 (q : ℝ) (j : ℕ) : ℝ := ∏ h ∈ Finset.range j, (1 - q ^ (h + 1))

/-- `x = -q^(2i) * KInfRoot(q,i)`. -/
def x137 (q : ℝ) (i : ℕ) : ℝ := -q ^ (2 * i) * ch13KInfRoot q i

/-- `H(q,X) = ∑_{j=0}^{M-1} (-X)^j q^{e(j)} ∏_{h=j+1}^{M-1} (1-q^h)`. -/
def H137 (q : ℝ) (i M : ℕ) (X : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (-X) ^ j * q ^ e137 i j *
    ∏ h ∈ Finset.Icc (j + 1) (M - 1), (1 - q ^ h)

/-- The selected zero satisfies the interval and the root equation. -/
lemma x137_spec (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i : ℕ) (hi : 1 ≤ i) :
    -(q ^ (2 * i))⁻¹ < ch13KInfRoot q i ∧
    ch13KInfRoot q i < -(q ^ (2 * i - 1))⁻¹ ∧
    k136F q (ch13KInfRoot q i) = 0 := by
  have h := theorem_13_6_1 q hq0 hq1 i (by omega)
  constructor
  · exact h.1
  constructor
  · exact h.2.1
  · have hc := k136F_cast q (ch13KInfRoot q i)
    have h0 : (k136F q (ch13KInfRoot q i) : ℂ) = 0 := by
      rw [hc]
      simpa using h.2.2
    exact Complex.ofReal_eq_zero.mp h0

/-- The normalized root lies strictly between `q` and `1`. -/
lemma x137_bounds (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i : ℕ) (hi : 1 ≤ i) :
    q < x137 q i ∧ x137 q i < 1 := by
  have hz := x137_spec q hq0 hq1 i hi
  have hq2i : 0 < q ^ (2 * i) := pow_pos hq0 _
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hneg : -q ^ (2 * i) < 0 := neg_lt_zero.mpr hq2i
  constructor
  · have h := mul_lt_mul_of_neg_left hz.2.1 hneg
    have heq : (-q ^ (2 * i)) * (-(q ^ (2 * i - 1))⁻¹) = q := by
      rw [neg_mul_neg, inv_eq_one_div, mul_one_div, div_eq_iff (pow_ne_zero _ hqne)]
      rw [← pow_succ']
      congr 1
      omega
    rw [heq] at h
    simpa only [x137] using h
  · have h := mul_lt_mul_of_neg_left hz.1 hneg
    have heq : (-q ^ (2 * i)) * (-(q ^ (2 * i))⁻¹) = 1 := by
      rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hqne)]
    rw [heq] at h
    simpa only [x137] using h

/-- The normalized root sum: `∑ (-x)^j q^{e(j)} / D_j = 0`. -/
lemma x137_sum_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i : ℕ) (hi : 1 ≤ i) :
    ∑' j : ℕ, (-x137 q i) ^ j * q ^ e137 i j / D137 q j = 0 := by
  have hz := x137_spec q hq0 hq1 i hi
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hqii : q ^ (i * (i - 1)) ≠ 0 := pow_ne_zero _ hqne
  have hz_eq : ch13KInfRoot q i = -x137 q i / q ^ (2 * i) := by
    unfold x137
    field_simp
  have hF := hz.2.2
  rw [hz_eq] at hF
  unfold k136F at hF
  have hcongr : (fun n : ℕ => k136A q n * q ^ (n * n + n) * (-x137 q i / q ^ (2 * i)) ^ n)
      = fun n : ℕ => (1 / q ^ (i * (i - 1))) * ((-x137 q i) ^ n * q ^ e137 i n / D137 q n) := by
    funext n
    have hq2i : q ^ (2 * i) ≠ 0 := pow_ne_zero _ hqne
    have hqii : q ^ (i * (i - 1)) ≠ 0 := pow_ne_zero _ hqne
    have hp : k136Poch q n ≠ 0 := by
      unfold k136Poch
      exact ne_of_gt (Finset.prod_pos (fun k _ =>
        sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega))))
    have he : ((e137 i n : ℕ) : ℤ) = ((n : ℤ) - i) * ((n : ℤ) - i + 1) := by
      unfold e137
      apply Int.toNat_of_nonneg
      rcases lt_trichotomy (0 : ℤ) ((n : ℤ) - i) with h | h | h
      · exact mul_nonneg h.le (by linarith)
      · rw [← h]; simp
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    have hexp : e137 i n + 2 * i * n = n * n + n + i * (i - 1) := by
      zify [hi]
      rw [he]
      ring
    have hpow : q ^ e137 i n * (q ^ (2 * i)) ^ n = q ^ (n * n + n) * q ^ (i * (i - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, hexp]
    have hpow' : q ^ (n * n + n) = q ^ e137 i n * (q ^ (2 * i)) ^ n / q ^ (i * (i - 1)) := by
      rw [hpow, mul_div_cancel_right₀ _ hqii]
    rw [k136A, show D137 q n = k136Poch q n from rfl, div_pow, hpow']
    field_simp [hp, hqii, pow_ne_zero n hq2i] <;> ring
  rw [hcongr] at hF
  rw [tsum_mul_left] at hF
  rcases mul_eq_zero.mp hF with h | h
  · exact absurd h (one_div_ne_zero hqii)
  · exact h

/-- The divided-difference factor of `H137`. -/
def G137 (q : ℝ) (i M : ℕ) (X Y : ℝ) : ℝ :=
  -∑ j ∈ Finset.range M, q ^ e137 i j * (∏ h ∈ Finset.Icc (j + 1) (M - 1), (1 - q ^ h)) *
     ∑ k ∈ Finset.range j, (-X) ^ k * (-Y) ^ (j - 1 - k)

lemma H137_sub (q : ℝ) (i M : ℕ) (X Y : ℝ) :
    H137 q i M X - H137 q i M Y = (X - Y) * G137 q i M X Y := by
  unfold H137 G137
  rw [← Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := geom_sum₂_mul (-X) (-Y) j
  linear_combination (-(q ^ e137 i j * ∏ h ∈ Finset.Icc (j + 1) (M - 1), (1 - q ^ h))) * hg

lemma e137_cast (i j : ℕ) : ((e137 i j : ℕ) : ℤ) = ((j : ℤ) - i) * ((j : ℤ) - i + 1) := by
  unfold e137
  apply Int.toNat_of_nonneg
  rcases lt_trichotomy (0 : ℤ) ((j : ℤ) - i) with h | h | h
  · exact mul_nonneg h.le (by linarith)
  · rw [← h]; simp
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)

lemma e137_eq_low (i j : ℕ) (hj : j ≤ i-1) : e137 i j = (i-j)*(i-j-1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain rfl : j = 0 := by omega
    simp [e137]
  have h1 : ((i-j:ℕ):ℤ) = (i:ℤ) - j := Nat.cast_sub (by omega)
  have h2 : ((i-j-1:ℕ):ℤ) = (i:ℤ) - j - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i-j), h1, Nat.cast_one]
  have : ((e137 i j:ℕ):ℤ) = (((i-j)*(i-j-1):ℕ):ℤ) := by
    rw [e137_cast, Nat.cast_mul, h1, h2]; ring
  exact Nat.cast_injective this

lemma e137_eq_high (i j : ℕ) (hj : i ≤ j) : e137 i j = (j-i)*(j-i+1) := by
  have h1 : ((j-i:ℕ):ℤ) = (j:ℤ) - i := Nat.cast_sub hj
  have : ((e137 i j:ℕ):ℤ) = (((j-i)*(j-i+1):ℕ):ℤ) := by
    rw [e137_cast, Nat.cast_mul, Nat.cast_add, h1, Nat.cast_one]
  exact Nat.cast_injective this

lemma e137_low_gap (i j : ℕ) (h : j + 2 ≤ i) : i - j ≤ e137 i j := by
  rw [e137_eq_low i j (by omega)]
  obtain ⟨u, hu⟩ : ∃ u, i - j = u + 2 := ⟨i - j - 2, by omega⟩
  rw [hu, show u + 2 - 1 = u + 1 by omega]; nlinarith

lemma D137_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) : 0 < D137 q j := by
  unfold D137
  exact Finset.prod_pos (fun h _ => sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega)))

lemma D137_ge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    (3/4:ℝ)^j ≤ D137 q j := by
  unfold D137
  calc (3/4:ℝ)^j = ∏ _h ∈ Finset.range j, (3/4:ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ h ∈ Finset.range j, (1 - q^(h+1)) := by
      apply Finset.prod_le_prod
      · intro h _; norm_num
      · intro h _
        have hqh : q^h ≤ 1 := pow_le_one₀ hq0.le (by linarith)
        have hqs : q^(h+1) = q * q^h := pow_succ' q h
        nlinarith

lemma inv_D137_le (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    1 / D137 q j ≤ (4/3:ℝ)^j := by
  have hDge := D137_ge q hq0 hq1 j
  have h := one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 3/4) j) hDge
  have h43 : ((3/4:ℝ)^j)⁻¹ = (4/3)^j := by
    rw [← inv_pow]
    norm_num
  simpa [one_div, h43] using h

lemma x137_term_bound_low (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i j : ℕ) (hi : 1 ≤ i)
    (hj : j + 2 ≤ i) :
    |(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)| ≤
      q^(e137 i j - (i-1-j)) / D137 q j := by
  have hx := x137_bounds q hq0 hq1 i hi
  have hx0 : 0 < x137 q i := lt_trans hq0 hx.1
  have hDpos : 0 < D137 q j := D137_pos q hq0 (by linarith) j
  have hxne : x137 q i ≠ 0 := ne_of_gt hx0
  have hqne : q ≠ 0 := ne_of_gt hq0
  have habs : |(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)|
      = x137 q i^j * q^(e137 i j) / (D137 q j * x137 q i^(i-1)) := by
    rw [abs_div, abs_div, abs_mul]
    simp only [abs_pow, abs_neg, abs_of_pos hq0, abs_of_pos hx0, abs_of_pos hDpos]
    ring
  rw [habs]
  have hXj : x137 q i^j / x137 q i^(i-1) = 1 / x137 q i^(i-1-j) := by
    have hsplit : x137 q i^(i-1) = x137 q i^j * x137 q i^(i-1-j) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    field_simp [pow_ne_zero _ hxne]
  have hjlt : j < i-1 := by omega
  have hqpow : q^(i-1-j) < x137 q i^(i-1-j) :=
    pow_lt_pow_left₀ hx.1 hq0.le (Nat.sub_ne_zero_of_lt hjlt)
  have hle : x137 q i^j / x137 q i^(i-1) ≤ 1 / q^(i-1-j) := by
    rw [hXj]
    exact one_div_le_one_div_of_le (pow_pos hq0 _) hqpow.le
  have hDne : D137 q j ≠ 0 := ne_of_gt hDpos
  have hqpowne : q^(i-1-j) ≠ 0 := pow_ne_zero _ hqne
  have hgap := e137_low_gap i j hj
  have hpow : q^(e137 i j) = q^(e137 i j - (i-1-j)) * q^(i-1-j) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc x137 q i^j * q^(e137 i j) / (D137 q j * x137 q i^(i-1))
      = (x137 q i^j / x137 q i^(i-1)) * (q^(e137 i j) / D137 q j) := by ring
    _ ≤ (1 / q^(i-1-j)) * (q^(e137 i j) / D137 q j) :=
        mul_le_mul_of_nonneg_right hle (div_pos (pow_pos hq0 _) hDpos).le
    _ = q^(e137 i j - (i-1-j)) / D137 q j := by
        rw [hpow]
        field_simp

lemma x137_term_bound_high (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i j : ℕ) (hi : 1 ≤ i)
    (hj : i+1 ≤ j) :
    |(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)| ≤
      q^(e137 i j) / D137 q j := by
  have hx := x137_bounds q hq0 hq1 i hi
  have hx0 : 0 < x137 q i := lt_trans hq0 hx.1
  have hx1 : x137 q i < 1 := hx.2
  have hDpos : 0 < D137 q j := D137_pos q hq0 (by linarith) j
  have hxne : x137 q i ≠ 0 := ne_of_gt hx0
  have habs : |(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)|
      = x137 q i^j * q^(e137 i j) / (D137 q j * x137 q i^(i-1)) := by
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hq0,
      abs_of_pos hx0, abs_of_pos hDpos]
    rw [div_div]
  rw [habs]
  have hXj : x137 q i^j / x137 q i^(i-1) = x137 q i^(j-(i-1)) := by
    rw [pow_sub₀ (x137 q i) hxne (by omega : i-1 ≤ j), div_eq_mul_inv]
  have hle : x137 q i^j / x137 q i^(i-1) ≤ 1 := by
    rw [hXj]
    exact pow_le_one₀ hx0.le hx1.le
  calc x137 q i^j * q^(e137 i j) / (D137 q j * x137 q i^(i-1))
      = (x137 q i^j / x137 q i^(i-1)) * (q^(e137 i j) / D137 q j) := by ring
    _ ≤ 1 * (q^(e137 i j) / D137 q j) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = q^(e137 i j) / D137 q j := by ring

/-- The normalized root tends to 1. -/
lemma x137_tendsto_one (i : ℕ) (hi : 1 ≤ i) :
    Tendsto (fun q : ℝ => x137 q i) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
  have hI : Set.Ioo (0:ℝ) (1/4) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT (by norm_num)
  have hD : ∀ j : ℕ, Tendsto (fun q : ℝ => D137 q j) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    intro j
    have hcont : Continuous (fun q : ℝ => D137 q j) := by unfold D137; fun_prop
    have h0 : D137 0 j = 1 := by unfold D137; simp
    have := hcont.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hkey : ∀ q ∈ Set.Ioo (0:ℝ) (1/4),
      1 / D137 q (i-1) - x137 q i / D137 q i =
        -∑' j, (if j = i-1 ∨ j = i then 0 else
          (-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)) := by
    intro q hq
    have hq0 : 0 < q := hq.1
    have hq1 : q < 1/4 := hq.2
    have hsum := x137_sum_zero q hq0 hq1 i hi
    have hx0 : 0 < x137 q i := lt_trans hq0 (x137_bounds q hq0 hq1 i hi).1
    set g : ℕ → ℝ := fun j => ((-x137 q i)^j * q^(e137 i j) / D137 q j) / (-x137 q i)^(i-1) with hgdef
    have hdiv : ∑' j, g j = 0 := by
      rw [hgdef]
      have hcongr : (fun j : ℕ => ((-x137 q i)^j * q^(e137 i j) / D137 q j) / (-x137 q i)^(i-1))
          = fun j : ℕ => ((-x137 q i)^(i-1))⁻¹ * ((-x137 q i)^j * q^(e137 i j) / D137 q j) := by
        funext j; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hcongr, tsum_mul_left, hsum, mul_zero]
    have hsummable : Summable g := by
      have hqne : q ≠ 0 := ne_of_gt hq0
      have hKsum : Summable (fun n : ℕ => k136A q n * q ^ (n * n + n) * (ch13KInfRoot q i) ^ n) :=
        k136F_term_summable q hq0 hq1 (ch13KInfRoot q i)
      have hKroot : ch13KInfRoot q i = -x137 q i / q ^ (2 * i) := by
        unfold x137
        field_simp
      have hcongr : g = fun n : ℕ => (q^(i*(i-1)) / (-x137 q i)^(i-1)) * (k136A q n * q ^ (n * n + n) * (ch13KInfRoot q i) ^ n) := by
        funext n
        simp only [hgdef]
        rw [hKroot]
        have hq2i : q ^ (2 * i) ≠ 0 := pow_ne_zero _ hqne
        have hqii : q ^ (i * (i - 1)) ≠ 0 := pow_ne_zero _ hqne
        have hp : k136Poch q n ≠ 0 := by
          unfold k136Poch
          exact ne_of_gt (Finset.prod_pos (fun k _ =>
            sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega))))
        have he : ((e137 i n : ℕ) : ℤ) = ((n : ℤ) - i) * ((n : ℤ) - i + 1) := by
          unfold e137
          apply Int.toNat_of_nonneg
          rcases lt_trichotomy (0 : ℤ) ((n : ℤ) - i) with h | h | h
          · exact mul_nonneg h.le (by linarith)
          · rw [← h]; simp
          · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
        have hexp : e137 i n + 2 * i * n = n * n + n + i * (i - 1) := by
          zify [hi]
          rw [he]
          ring
        have hpow : q ^ e137 i n * (q ^ (2 * i)) ^ n = q ^ (n * n + n) * q ^ (i * (i - 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add, hexp]
        have hpow' : q ^ (n * n + n) = q ^ e137 i n * (q ^ (2 * i)) ^ n / q ^ (i * (i - 1)) := by
          rw [hpow, mul_div_cancel_right₀ _ hqii]
        rw [k136A, show D137 q n = k136Poch q n from rfl, div_pow, hpow']
        field_simp [hp, hqii, pow_ne_zero n hq2i] <;> ring
      rw [hcongr]
      exact hKsum.mul_left _
    have hsummable' : Summable (fun j : ℕ => if j = i-1 then 0 else g j) := by
      have h := hsummable.update (i-1) 0
      have hfun : (fun j : ℕ => if j = i-1 then 0 else g j) = Function.update g (i-1) 0 := by
        funext j; rw [Function.update_apply]
      rwa [hfun]
    have hs1 := hsummable.tsum_eq_add_tsum_ite (i-1)
    have hs2 := hsummable'.tsum_eq_add_tsum_ite i
    have hne : i ≠ i-1 := by omega
    simp only [hne, if_false] at hs2
    have htail_congr : (fun j : ℕ => if j = i then 0 else (if j = i-1 then 0 else g j))
        = fun j : ℕ => if j = i-1 ∨ j = i then 0 else g j := by
      funext j; by_cases hj1 : j = i-1 <;> by_cases hj2 : j = i <;> simp [hj1, hj2]
    rw [htail_congr] at hs2
    have hxne : (-x137 q i) ^ (i-1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hx0.ne')
    have hg1 : g (i-1) = 1 / D137 q (i-1) := by
      have he1 : e137 i (i-1) = 0 := by
        unfold e137
        have : ((i-1:ℕ):ℤ) = (i:ℤ) - 1 := by rw [Nat.cast_sub hi]; norm_num
        simp [this]
      simp only [hgdef, he1, pow_zero, mul_one]
      rw [div_right_comm, div_self hxne]
    have hg2 : g i = -x137 q i / D137 q i := by
      have he2 : e137 i i = 0 := by
        unfold e137
        simp
      simp only [hgdef, he2, pow_zero, mul_one]
      have hxpow : (-x137 q i)^i = (-x137 q i) * (-x137 q i)^(i-1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hxpow, div_right_comm, mul_div_assoc, div_self hxne, mul_one]
    rw [hg1] at hs1
    rw [hg2] at hs2
    linear_combination hdiv - hs1 - hs2
  have htail : Tendsto (fun q => ∑' j, (if j = i-1 ∨ j = i then 0 else
          (-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
    let f : ℝ → ℕ → ℝ := fun q j => if j = i-1 ∨ j = i then 0 else
        (-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)
    let bound : ℕ → ℝ := fun j => if j ≤ i-2 then (1/4)*(4/3)^j else 4^(i-1)*(1/3)^j
    have hpow0 : ∀ k : ℕ, 0 < k → Tendsto (fun q : ℝ => q^k)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
      intro k hk
      have h : Tendsto (fun q : ℝ => q^k) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ((0:ℝ)^k)) :=
        (continuous_pow k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [zero_pow hk.ne'] using h
    have hlim : ∀ j : ℕ, Tendsto (fun q : ℝ => f q j)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
      intro j
      by_cases hj : j = i-1 ∨ j = i
      · simp only [f, hj, if_true]
        exact tendsto_const_nhds
      · have hjne1 : j ≠ i-1 := fun h => hj (Or.inl h)
        have hjne2 : j ≠ i := fun h => hj (Or.inr h)
        by_cases hjlow : j ≤ i-2
        · have hk : 0 < e137 i j - (i-1-j) := by
            have := e137_low_gap i j (by omega)
            omega
          have hlim' : Tendsto (fun q : ℝ => q^(e137 i j - (i-1-j)) / D137 q j)
              (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
            have := (hpow0 _ hk).div (hD j) one_ne_zero
            rwa [zero_div] at this
          refine squeeze_zero_norm' ?_ hlim'
          filter_upwards [hI] with q hq
          simp only [f, hj, if_false]
          exact x137_term_bound_low q hq.1 hq.2 i j hi (by omega)
        · have hjhigh : i+1 ≤ j := by omega
          have hk : 0 < e137 i j := by
            rw [e137_eq_high i j (by omega : i ≤ j)]
            exact Nat.mul_pos (by omega) (by omega)
          have hlim' : Tendsto (fun q : ℝ => q^(e137 i j) / D137 q j)
              (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
            have := (hpow0 _ hk).div (hD j) one_ne_zero
            rwa [zero_div] at this
          refine squeeze_zero_norm' ?_ hlim'
          filter_upwards [hI] with q hq
          simp only [f, hj, if_false]
          exact x137_term_bound_high q hq.1 hq.2 i j hi hjhigh
    have hbound : ∀ᶠ q in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ j : ℕ, ‖f q j‖ ≤ bound j := by
      filter_upwards [hI] with q hq
      intro j
      by_cases hj : j = i-1 ∨ j = i
      · simp only [f, hj, if_true, norm_zero]
        by_cases hjlow : j ≤ i-2
        · simp only [bound, if_pos hjlow]; positivity
        · simp only [bound, if_neg hjlow]; positivity
      · have hjne1 : j ≠ i-1 := fun h => hj (Or.inl h)
        have hjne2 : j ≠ i := fun h => hj (Or.inr h)
        by_cases hjlow : j ≤ i-2
        · simp only [f, hj, if_false, bound, if_pos hjlow]
          have h1 := x137_term_bound_low q hq.1 hq.2 i j hi (by omega)
          have hk : 1 ≤ e137 i j - (i-1-j) := by
            have := e137_low_gap i j (by omega)
            omega
          have h2 : q^(e137 i j - (i-1-j)) ≤ q :=
            pow_le_of_le_one hq.1.le (by linarith [hq.2]) (by omega)
          have hDpos : 0 < D137 q j := D137_pos q hq.1 (by linarith [hq.2]) j
          have h3 : q / D137 q j ≤ q * (4/3)^j := by
            have hinv := inv_D137_le q hq.1 hq.2 j
            calc q / D137 q j = q * (1 / D137 q j) := by ring
              _ ≤ q * (4/3)^j := mul_le_mul_of_nonneg_left hinv hq.1.le
          calc ‖(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)‖
              ≤ q^(e137 i j - (i-1-j)) / D137 q j := h1
            _ ≤ q / D137 q j := div_le_div_of_nonneg_right h2 hDpos.le
            _ ≤ q * (4/3)^j := h3
            _ ≤ (1/4)*(4/3)^j := by
                exact mul_le_mul_of_nonneg_right hq.2.le (by positivity)
        · have hjhigh : i+1 ≤ j := by omega
          simp only [f, hj, if_false, bound, if_neg hjlow]
          have h1 := x137_term_bound_high q hq.1 hq.2 i j hi hjhigh
          have hDpos : 0 < D137 q j := D137_pos q hq.1 (by linarith [hq.2]) j
          have hege : j-i+1 ≤ e137 i j := by
            rw [e137_eq_high i j (by omega : i ≤ j)]
            have h1 : 1 ≤ j-i := by omega
            calc j-i+1 = 1*(j-i+1) := by ring
              _ ≤ (j-i)*(j-i+1) := Nat.mul_le_mul_right _ h1
          have h2 : q^(e137 i j) / D137 q j ≤ q^(j-i+1) * (4/3)^j := by
            have hqle : q^(e137 i j) ≤ q^(j-i+1) :=
              pow_le_pow_of_le_one hq.1.le (by linarith [hq.2]) hege
            have hinv := inv_D137_le q hq.1 hq.2 j
            calc q^(e137 i j) / D137 q j = q^(e137 i j) * (1 / D137 q j) := by ring
              _ ≤ q^(j-i+1) * (4/3)^j :=
                  mul_le_mul hqle hinv (div_pos one_pos hDpos).le (pow_pos hq.1 _).le
          have h3 : q^(j-i+1) * (4/3)^j ≤ 4^(i-1) * (1/3)^j := by
            have hqle : q^(j-i+1) ≤ (1/4:ℝ)^(j-i+1) :=
              pow_le_pow_left₀ hq.1.le (by linarith [hq.2]) _
            have hcalc : (1/4:ℝ)^(j-i+1) * (4/3)^j = 4^(i-1) * (1/3)^j := by
              have hj' : j = (i-1) + (j-i+1) := by omega
              have h14 : (1/4:ℝ)^(j-i+1) * 4^(j-i+1) = 1 := by
                rw [← mul_pow]; norm_num
              have h43 : (4/3:ℝ)^j = 4^j * (1/3)^j := by
                rw [← mul_pow]; norm_num
              have h4j : (4:ℝ)^j = 4^(i-1) * 4^(j-i+1) := by
                rw [← pow_add, ← hj']
              calc (1/4:ℝ)^(j-i+1) * (4/3)^j
                  = (1/4:ℝ)^(j-i+1) * (4^(i-1) * 4^(j-i+1) * (1/3)^j) := by
                    rw [h43, h4j]
                _ = ((1/4:ℝ)^(j-i+1) * 4^(j-i+1)) * (4^(i-1) * (1/3)^j) := by ring
                _ = 4^(i-1) * (1/3)^j := by rw [h14, one_mul]
            calc q^(j-i+1) * (4/3)^j ≤ (1/4)^(j-i+1) * (4/3)^j :=
                  mul_le_mul_of_nonneg_right hqle (by positivity)
              _ = 4^(i-1) * (1/3)^j := hcalc
          calc ‖(-x137 q i)^j * q^(e137 i j) / D137 q j / (-x137 q i)^(i-1)‖
              ≤ q^(e137 i j) / D137 q j := h1
            _ ≤ q^(j-i+1) * (4/3)^j := h2
            _ ≤ 4^(i-1) * (1/3)^j := h3
    have hbound_sum : Summable bound := by
      have hgeom : Summable (fun j : ℕ => (4:ℝ)^(i-1) * (1/3)^j) :=
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/3:ℝ)‖ < 1)).mul_left _
      refine hgeom.of_norm_bounded (fun j => ?_)
      by_cases hjlow : j ≤ i-2
      · rw [Real.norm_of_nonneg (by
            simp only [bound, if_pos hjlow]
            exact mul_nonneg (by norm_num) (pow_pos (by norm_num) _).le)]
        simp only [bound, if_pos hjlow]
        have hle : (4:ℝ)^j ≤ 4^(i-1) * 4 := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega)
        have h43 : (4/3:ℝ)^j = 4^j * (1/3)^j := by
          rw [← mul_pow]; norm_num
        have h13 : (0:ℝ) ≤ (1/3)^j := by positivity
        rw [h43]
        calc (1/4:ℝ) * (4^j * (1/3)^j) = ((1/4) * 4^j) * (1/3)^j := by ring
          _ ≤ 4^(i-1) * (1/3)^j :=
              mul_le_mul_of_nonneg_right (by linarith) h13
      · rw [Real.norm_of_nonneg (by simp only [bound, if_neg hjlow]; positivity)]
        simp only [bound, if_neg hjlow]
        exact le_rfl
    have hmain := tendsto_tsum_of_dominated_convergence
      (𝓕 := nhdsWithin (0:ℝ) (Set.Ioi 0)) (f := f) (g := fun _ => 0)
      (bound := bound) hbound_sum hlim hbound
    simpa [f] using hmain
  have hmain : Tendsto (fun q : ℝ => 1 / D137 q (i-1) - x137 q i / D137 q i)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa using htail.neg)
    filter_upwards [hI] with q hq
    exact (hkey q hq).symm
  have hD1 := hD (i-1)
  have hD2 := hD i
  have h1 : Tendsto (fun q : ℝ => 1 / D137 q (i-1)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    have := hD1.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa using this
  have h2 : Tendsto (fun q : ℝ => 1 / D137 q i) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    have := hD2.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa using this
  have h3 : Tendsto (fun q : ℝ => D137 q i / D137 q (i-1)
        - D137 q i * (1 / D137 q (i-1) - x137 q i / D137 q i))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    have := (hD2.div hD1 one_ne_zero).sub (hD2.mul hmain)
    simpa using this
  refine Tendsto.congr' ?_ h3
  filter_upwards [hI] with q hq
  have hq0 : 0 < q := hq.1
  have hq1 : q < 1/4 := hq.2
  have hD1ne : D137 q (i-1) ≠ 0 := by
    unfold D137
    exact ne_of_gt (Finset.prod_pos (fun h _ =>
      sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega))))
  have hD2ne : D137 q i ≠ 0 := by
    unfold D137
    exact ne_of_gt (Finset.prod_pos (fun h _ =>
      sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega))))
  field_simp <;> ring

lemma x137_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 1 ≤ i) :
    Summable (fun n : ℕ => (-x137 q i) ^ n * q ^ e137 i n / D137 q n) := by
  have hqne : q ≠ 0 := hq0.ne'
  have hqii : q ^ (i * (i - 1)) ≠ 0 := pow_ne_zero _ hqne
  have hK := k136F_term_summable q hq0 hq1 (ch13KInfRoot q i)
  have hz_eq : ch13KInfRoot q i = -x137 q i / q ^ (2 * i) := by unfold x137; field_simp
  rw [hz_eq] at hK
  have hcongr : (fun n : ℕ => k136A q n * q ^ (n * n + n) * (-x137 q i / q ^ (2 * i)) ^ n)
      = fun n : ℕ => (1 / q ^ (i * (i - 1))) * ((-x137 q i) ^ n * q ^ e137 i n / D137 q n) := by
    funext n
    have hq2i : q ^ (2 * i) ≠ 0 := pow_ne_zero _ hqne
    have hqii : q ^ (i * (i - 1)) ≠ 0 := pow_ne_zero _ hqne
    have hp : k136Poch q n ≠ 0 := by
      unfold k136Poch
      exact ne_of_gt (Finset.prod_pos (fun k _ =>
        sub_pos.mpr (pow_lt_one₀ hq0.le (by linarith) (by omega))))
    have he : ((e137 i n : ℕ) : ℤ) = ((n : ℤ) - i) * ((n : ℤ) - i + 1) := by
      unfold e137
      apply Int.toNat_of_nonneg
      rcases lt_trichotomy (0 : ℤ) ((n : ℤ) - i) with h | h | h
      · exact mul_nonneg h.le (by linarith)
      · rw [← h]; simp
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    have hexp : e137 i n + 2 * i * n = n * n + n + i * (i - 1) := by
      zify [hi]
      rw [he]
      ring
    have hpow : q ^ e137 i n * (q ^ (2 * i)) ^ n = q ^ (n * n + n) * q ^ (i * (i - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, hexp]
    have hpow' : q ^ (n * n + n) = q ^ e137 i n * (q ^ (2 * i)) ^ n / q ^ (i * (i - 1)) := by
      rw [hpow, mul_div_cancel_right₀ _ hqii]
    rw [k136A, show D137 q n = k136Poch q n from rfl, div_pow, hpow']
    field_simp [hp, hqii, pow_ne_zero n hq2i] <;> ring
  rw [hcongr] at hK
  exact (summable_mul_left_iff (one_div_ne_zero hqii)).1 hK

lemma D137_mul_tail (q : ℝ) (j M : ℕ) (hj : j < M) :
    D137 q j * ∏ h ∈ Finset.Icc (j + 1) (M - 1), (1 - q ^ h) = D137 q (M - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, M - 1 = j + d := ⟨M - 1 - j, by omega⟩
  rw [hd, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
    show j + d + 1 - (j + 1) = d by omega]
  unfold D137
  rw [Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [show j + 1 + k = j + k + 1 by omega]

lemma H137_root_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i N M : ℕ) (hi : 1 ≤ i)
    (hiM : i < M) (hNM : N ≤ (M - i) * (M - i + 1)) :
    ‖H137 q i M (x137 q i)‖ ≤ (4/3:ℝ)^M * (3/2) * q^N := by
  have hx := x137_bounds q hq0 hq1 i hi
  have hx0 : 0 < x137 q i := hq0.trans hx.1
  have hsplit := (x137_summable q hq0 hq1 i hi).sum_add_tsum_nat_add M
  rw [x137_sum_zero q hq0 hq1 i hi] at hsplit
  have hH : H137 q i M (x137 q i) = D137 q (M-1) *
      ∑ j ∈ Finset.range M, (-x137 q i)^j * q^e137 i j / D137 q j := by
    unfold H137; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← D137_mul_tail q j M (Finset.mem_range.1 hj)]
    have := (D137_pos q hq0 (by linarith [hq1]) j).ne'
    field_simp
  rw [hH, eq_neg_of_add_eq_zero_left hsplit, norm_mul, norm_neg]
  have hD1 : ‖D137 q (M-1)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (D137_pos q hq0 (by linarith [hq1]) _).le]; unfold D137
    exact Finset.prod_le_one (fun h _ => (sub_pos.2 (pow_lt_one₀ hq0.le (by linarith) (by omega))).le)
      (fun h _ => by linarith [pow_pos hq0 (h+1)])
  have hg : HasSum (fun t : ℕ => q^N * (4/3:ℝ)^M * (1/3)^t) (q^N * (4/3)^M * (1 - 1/3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hT : ‖∑' t : ℕ, (-x137 q i) ^ (t+M) * q^(e137 i (t+M)) / D137 q (t+M)‖
      ≤ q^N * (4/3:ℝ)^M * (1 - 1/3)⁻¹ := by
    refine tsum_of_norm_bounded
      (f := fun t : ℕ => (-x137 q i) ^ (t+M) * q^(e137 i (t+M)) / D137 q (t+M)) hg fun t => ?_
    have he : N + t ≤ e137 i (t+M) := by
      rw [e137_eq_high i (t+M) (by omega), show t + M - i = t + (M-i) by omega]
      generalize M - i = u at hNM ⊢
      nlinarith [Nat.zero_le (t*t), Nat.zero_le (t*u)]
    have hDpos := D137_pos q hq0 (by linarith [hq1]) (t+M)
    have hqe : q^(e137 i (t+M)) ≤ q^N * q^t := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le (by linarith) he
    have hqt : q^t * (4/3:ℝ)^t ≤ (1/3)^t := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [hq0]) (by linarith [hq1]) t
    simp only [norm_div, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hx0.le,
      Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg hDpos.le]
    calc x137 q i ^ (t+M) * q^(e137 i (t+M)) / D137 q (t+M)
        = x137 q i ^ (t+M) * q^(e137 i (t+M)) * (1 / D137 q (t+M)) := by ring
      _ ≤ 1 * (q^N * q^t) * (4/3:ℝ)^(t+M) :=
          mul_le_mul (mul_le_mul (pow_le_one₀ hx0.le hx.2.le) hqe (pow_pos hq0 _).le zero_le_one)
            (inv_D137_le q hq0 hq1 _) (one_div_pos.2 hDpos).le
            (by rw [one_mul]; exact mul_nonneg (pow_pos hq0 N).le (pow_pos hq0 t).le)
      _ = q^N * (4/3:ℝ)^M * (q^t * (4/3)^t) := by ring
      _ ≤ q^N * (4/3:ℝ)^M * (1/3)^t :=
          mul_le_mul_of_nonneg_left hqt (mul_pos (pow_pos hq0 N) (pow_pos (by norm_num) _)).le
  calc ‖D137 q (M-1)‖ * ‖_‖ ≤ 1 * (q^N * (4/3)^M * (1 - 1/3)⁻¹) :=
        mul_le_mul hD1 hT (norm_nonneg _) zero_le_one
    _ = (4/3:ℝ)^M * (3/2) * q^N := by ring

lemma G137_zero (i M : ℕ) (hi : 1 ≤ i) (hiM : i < M) : G137 0 i M 1 1 = (-1:ℝ) ^ i := by
  have hprod : ∀ j, ∏ h ∈ Finset.Icc (j + 1) (M - 1), (1 - (0:ℝ) ^ h) = 1 := fun j =>
    Finset.prod_eq_one fun h hh => by
      rw [zero_pow (by simp only [Finset.mem_Icc] at hh; omega), sub_zero]
  have hin : ∀ j, ∑ k ∈ Finset.range j, (-(1:ℝ)) ^ k * (-1) ^ (j - 1 - k) = j * (-1) ^ (j - 1) :=
    fun j => geom_sum₂_self _ j
  have he1 : e137 i (i-1) = 0 := by
    have h := e137_cast i (i-1); rw [Nat.cast_sub hi, Nat.cast_one] at h
    rw [← Nat.cast_inj (R := ℤ), h]; push_cast; ring
  have he2 : e137 i i = 0 := by unfold e137; simp
  unfold G137
  rw [Finset.sum_eq_add_of_mem (i - 1) i (Finset.mem_range.2 (by omega))
      (Finset.mem_range.2 hiM) (by omega) ?_]
  · rw [he1, he2, hprod, hprod, hin, hin]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rcases m with _ | m
    · norm_num
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  · intro j _ hj
    have hne : e137 i j ≠ 0 := by
      intro h0; have hc := e137_cast i j
      rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero] at hc
      rcases hc with h | h <;> omega
    rw [zero_pow hne, zero_mul, zero_mul]

/-- The normalized root expansion, shared by displays 2–5. -/
lemma normalized_root_expansion (i N M : ℕ) (hi : 1 ≤ i) (hiM : i ≤ M)
    (hN : 0 < N) (hNM : N ≤ (M - i) * (M - i + 1))
    (P : Polynomial ℝ) (hP0 : P.eval 0 = 1)
    (hdiv : ∃ W : Polynomial ℝ, ∀ q, H137 q i M (P.eval q) = q ^ N * W.eval q) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => x137 q i - P.eval q)
      (fun q : ℝ => q ^ N) := by
  obtain ⟨W, hW⟩ := hdiv
  have hiM' : i < M := by
    by_contra h
    have : M - i = 0 := by omega
    rw [this] at hNM; omega
  have hI : Set.Ioo (0:ℝ) (1/4) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT (by norm_num)
  have hP : Tendsto (fun q => P.eval q) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 1) := by
    have h : Tendsto (fun q => P.eval q) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 (P.eval 0)) :=
      (P.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hP0] at h
  have hGc : Continuous (fun p : ℝ × ℝ × ℝ => G137 p.1 i M p.2.1 p.2.2) := by
    unfold G137
    apply Continuous.neg
    apply continuous_finsetSum
    intro j hj
    apply Continuous.mul
    · apply Continuous.mul
      · exact continuous_fst.pow _
      · apply continuous_finsetProd
        intro h hh
        exact continuous_const.sub (continuous_fst.pow _)
    · apply continuous_finsetSum
      intro k hk
      exact (((continuous_fst.comp continuous_snd).neg).pow k).mul
        (((continuous_snd.comp continuous_snd).neg).pow (j-1-k))
  have hmap : Tendsto (fun q : ℝ => (q, x137 q i, P.eval q))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 ((0:ℝ), 1, 1)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
      ((x137_tendsto_one i hi).prodMk_nhds hP)
  have hG : Tendsto (fun q => G137 q i M (x137 q i) (P.eval q))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 ((-1:ℝ)^i)) := by
    have h := hGc.tendsto ((0:ℝ), 1, 1) |>.comp hmap
    rw [G137_zero i M hi hiM'] at h
    exact h
  have hGev := hG.norm.eventually_const_lt (show (1/2:ℝ) < ‖(-1:ℝ)^i‖ by norm_num)
  have hWt : Tendsto (fun q => ‖W.eval q‖) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (𝓝 ‖W.eval 0‖) :=
    ((W.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).norm
  have hWev := hWt.eventually_lt_const (lt_add_one ‖W.eval 0‖)
  refine Asymptotics.IsBigO.of_bound (2 * ((4/3:ℝ)^M * (3/2) + (‖W.eval 0‖ + 1))) ?_
  filter_upwards [hI, hGev, hWev] with q hq hGq hWq
  have hsub := H137_sub q i M (x137 q i) (P.eval q)
  rw [hW q] at hsub
  have hb := H137_root_bound q hq.1 hq.2 i N M hi hiM' hNM
  have hqN : ‖q ^ N‖ = q ^ N := Real.norm_of_nonneg (pow_pos hq.1 N).le
  have hprod : ‖x137 q i - P.eval q‖ * ‖G137 q i M (x137 q i) (P.eval q)‖
      ≤ ((4/3:ℝ)^M * (3/2) + (‖W.eval 0‖ + 1)) * q ^ N := by
    rw [← norm_mul, ← hsub]
    calc ‖H137 q i M (x137 q i) - q ^ N * W.eval q‖
        ≤ ‖H137 q i M (x137 q i)‖ + ‖q ^ N * W.eval q‖ := norm_sub_le _ _
      _ ≤ (4/3:ℝ)^M * (3/2) * q^N + q^N * (‖W.eval 0‖ + 1) := by
          rw [norm_mul, hqN]
          exact add_le_add hb (mul_le_mul_of_nonneg_left hWq.le (pow_pos hq.1 N).le)
      _ = _ := by ring
  rw [hqN]
  linarith [mul_le_mul_of_nonneg_left hGq.le (norm_nonneg (x137 q i - P.eval q))]

end
end RamanujanLostNotebook.PartI


