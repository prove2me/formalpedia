-- Prove2me | Definitions.hex_05.hex_ca.Def_RNotes_PartI_Chapter11_Entry_11_2_2
-- name    : RNotes_PartI_Chapter11_Entry_11_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:00.47266+00:00
-- url     : https://prove2.me/theorems/05caacf3-239c-5879-aeb7-4acf87a469a7
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_2_2 of the rnote repository at 70aab5fc.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.2.2

Andrews--Berndt, printed pp. 252--253, one-based PDF pp. 256--257 (lost
notebook p. 24).  `G`, `H` are (11.1.1)--(11.1.2).

Transcription, `|q| < 1`:

* (11.2.5)  `∑_{n≥0} (-1)^n q^{3n^2}    / ((q^4;q^4)_n (-q;q^2)_n)     = G(q) / (-q;q)_∞`
* (11.2.6)  `∑_{n≥0} (-1)^n q^{3n^2-2n} / ((q^4;q^4)_n (-q;q^2)_n)     = H(q) / (-q;q)_∞`
* (11.2.7)  `∑_{n≥0} (-1)^n q^{3n^2+2n} / ((q^4;q^4)_n (-q;q^2)_{n+1}) = H(q) / (-q;q)_∞`

Lean propositions: `Entry_11_2_2.part01`--`part03` of `Statements`.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i):
residuals `< 5e-41`.  Verdict: TRUE (all three).

(11.2.5), (11.2.6) are Rogers' identities (Slater (15), (19)); left open.
(11.2.7) is deduced from (11.2.6) exactly as on printed p. 253: the two left
sides have equal sums, by the termwise telescoping identity
`A_n = B_n + c_{n-1} - c_n` (`c_{-1} := 0`) proved below, where
`c_n = (-1)^n q^{3n^2+4n+1} / ((q^4;q^4)_n (-q;q^2)_{n+1})`.
This part of the argument is fully formal (`lhs7_eq_lhs6`); the remaining
debt of (11.2.7) is exactly (11.2.6).
-/

namespace RNotes.PartI.Chapter11.Entry_11_2_2

open RNotes
open Filter

/-- Term of (11.2.6). -/
noncomputable def B (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 - 2 * n) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) n)

/-- Term of (11.2.7). -/
noncomputable def A (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) (n + 1))

/-- Telescoping correction. -/
noncomputable def C (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 4 * n + 1) /
    (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) (n + 1))

lemma one_sub_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz
  exact lt_irrefl _ hz

lemma one_sub_norm_le {z : ℂ} : 1 - ‖z‖ ≤ ‖1 - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rwa [norm_one] at this

lemma fac4_norm {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : ‖q ^ 4 * (q ^ 4) ^ j‖ ≤ ‖q‖ := by
  rw [← pow_mul, ← pow_add, norm_pow]
  calc ‖q‖ ^ (4 + 4 * j) ≤ ‖q‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
    _ = ‖q‖ := pow_one _

lemma fac2_norm {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : ‖(-q) * (q ^ 2) ^ j‖ ≤ ‖q‖ := by
  rw [norm_mul, norm_neg, ← pow_mul, norm_pow]
  calc ‖q‖ * ‖q‖ ^ (2 * j) ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
    _ = ‖q‖ := mul_one _

lemma poch4_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : poch (q ^ 4) (q ^ 4) n ≠ 0 := by
  unfold poch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact one_sub_ne_zero_of_norm_lt ((fac4_norm hq j).trans_lt hq)

lemma poch2_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : poch (-q) (q ^ 2) n ≠ 0 := by
  unfold poch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact one_sub_ne_zero_of_norm_lt ((fac2_norm hq j).trans_lt hq)

lemma pow_succ_sq_sub (n : ℕ) : 3 * (n + 1) ^ 2 - 2 * (n + 1) = 3 * n ^ 2 + 4 * n + 1 := by
  have h : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + 4 * n + 1 + 2 * (n + 1) := by ring
  omega

lemma A_zero (q : ℂ) (hq : ‖q‖ < 1) : A q 0 = B q 0 - C q 0 := by
  have h1 : (1 : ℂ) + q ≠ 0 := by
    have := one_sub_ne_zero_of_norm_lt (z := -q) (by rwa [norm_neg])
    simpa [sub_eq_add_neg] using this
  simp only [A, B, C, poch, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num
  rw [inv_eq_one_div, eq_sub_iff_add_eq, ← add_div, div_self h1]

lemma A_succ (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    A q (n + 1) = B q (n + 1) + C q n - C q (n + 1) := by
  have hP := poch4_ne hq n
  have hQ := poch2_ne hq (n + 1)
  have hx : (1 : ℂ) - q ^ 4 * (q ^ 4) ^ n ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac4_norm hq n).trans_lt hq)
  have hy : (1 : ℂ) - (-q) * (q ^ 2) ^ (n + 1) ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac2_norm hq (n + 1)).trans_lt hq)
  unfold A B C
  rw [pow_succ_sq_sub]
  rw [show poch (q ^ 4) (q ^ 4) (n + 1) = poch (q ^ 4) (q ^ 4) n * (1 - q ^ 4 * (q ^ 4) ^ n)
      from Finset.prod_range_succ _ _]
  rw [show poch (-q) (q ^ 2) (n + 1 + 1) =
      poch (-q) (q ^ 2) (n + 1) * (1 - (-q) * (q ^ 2) ^ (n + 1))
      from Finset.prod_range_succ _ _]
  have e1 : q ^ (3 * (n + 1) ^ 2 + 2 * (n + 1)) =
      q ^ (3 * n ^ 2 + 4 * n + 1) * q ^ (4 * n + 4) := by
    rw [← pow_add]; congr 1; ring
  have e2 : q ^ (3 * (n + 1) ^ 2 + 4 * (n + 1) + 1) =
      q ^ (3 * n ^ 2 + 4 * n + 1) * q ^ (6 * n + 7) := by
    rw [← pow_add]; congr 1; ring
  rw [e1, e2]
  rw [show (1 : ℂ) - -q * (q ^ 2) ^ (n + 1) = 1 + q ^ (2 * n + 3) by ring] at hy ⊢
  rw [show (1 : ℂ) - q ^ 4 * (q ^ 4) ^ n = 1 - q ^ (4 * n + 4) by ring] at hx ⊢
  rw [show q ^ (6 * n + 7) = q ^ (4 * n + 4) * q ^ (2 * n + 3) by rw [← pow_add]; ring_nf]
  generalize q ^ (2 * n + 3) = y at hy ⊢
  generalize q ^ (4 * n + 4) = x at hx ⊢
  generalize q ^ (3 * n ^ 2 + 4 * n + 1) = E
  rw [pow_succ (-1 : ℂ) n]
  generalize ((-1 : ℂ) ^ n) = s
  field_simp
  ring

/-- Ratio-test helper: if `‖f (n+1)‖ ≤ K ρ^n ‖f n‖` with `ρ < 1`, then `f` is summable. -/
lemma summable_of_ratio_geom (f : ℕ → ℂ) {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ n, ‖f (n + 1)‖ ≤ K * ρ ^ n * ‖f n‖) : Summable f := by
  have ht : Tendsto (fun n : ℕ => K * ρ ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul K
  have hev : ∀ᶠ n in atTop, K * ρ ^ n ≤ 1 / 2 :=
    ht.eventually (ge_mem_nhds (by norm_num))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  exact (h n).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

lemma norm_inv_fac_le {q : ℂ} (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ ‖q‖) :
    ‖(1 - z)⁻¹‖ ≤ (1 - ‖q‖)⁻¹ := by
  have hpos : 0 < 1 - ‖q‖ := by linarith
  rw [norm_inv]
  exact inv_anti₀ hpos ((by linarith : 1 - ‖q‖ ≤ 1 - ‖z‖).trans one_sub_norm_le)

lemma B_succ (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    B q (n + 1) = B q n * (-(q ^ (6 * n + 1)) * (1 - q ^ 4 * (q ^ 4) ^ n)⁻¹ *
      (1 - (-q) * (q ^ 2) ^ n)⁻¹) := by
  have hP := poch4_ne hq n
  have hQ := poch2_ne hq n
  have hx : (1 : ℂ) - q ^ 4 * (q ^ 4) ^ n ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac4_norm hq n).trans_lt hq)
  have hy : (1 : ℂ) - (-q) * (q ^ 2) ^ n ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac2_norm hq n).trans_lt hq)
  unfold B
  rw [pow_succ_sq_sub]
  rw [show poch (q ^ 4) (q ^ 4) (n + 1) = poch (q ^ 4) (q ^ 4) n * (1 - q ^ 4 * (q ^ 4) ^ n)
      from Finset.prod_range_succ _ _]
  rw [show poch (-q) (q ^ 2) (n + 1) = poch (-q) (q ^ 2) n * (1 - (-q) * (q ^ 2) ^ n)
      from Finset.prod_range_succ _ _]
  have he : q ^ (3 * n ^ 2 + 4 * n + 1) = q ^ (3 * n ^ 2 - 2 * n) * q ^ (6 * n + 1) := by
    rw [← pow_add]
    congr 1
    have : 2 * n ≤ 3 * n ^ 2 := by nlinarith
    omega
  rw [he]
  field_simp
  ring

lemma C_succ (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    C q (n + 1) = C q n * (-(q ^ (6 * n + 7)) * (1 - q ^ 4 * (q ^ 4) ^ n)⁻¹ *
      (1 - (-q) * (q ^ 2) ^ (n + 1))⁻¹) := by
  have hP := poch4_ne hq n
  have hQ := poch2_ne hq (n + 1)
  have hx : (1 : ℂ) - q ^ 4 * (q ^ 4) ^ n ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac4_norm hq n).trans_lt hq)
  have hy : (1 : ℂ) - (-q) * (q ^ 2) ^ (n + 1) ≠ 0 :=
    one_sub_ne_zero_of_norm_lt ((fac2_norm hq (n + 1)).trans_lt hq)
  unfold C
  rw [show poch (q ^ 4) (q ^ 4) (n + 1) = poch (q ^ 4) (q ^ 4) n * (1 - q ^ 4 * (q ^ 4) ^ n)
      from Finset.prod_range_succ _ _]
  rw [show poch (-q) (q ^ 2) (n + 1 + 1) =
      poch (-q) (q ^ 2) (n + 1) * (1 - (-q) * (q ^ 2) ^ (n + 1))
      from Finset.prod_range_succ _ _]
  have he : q ^ (3 * (n + 1) ^ 2 + 4 * (n + 1) + 1) =
      q ^ (3 * n ^ 2 + 4 * n + 1) * q ^ (6 * n + 7) := by
    rw [← pow_add]; congr 1; ring
  rw [he]
  field_simp
  ring

lemma ratio_bound {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) {z w : ℂ} (hz : ‖z‖ ≤ ‖q‖)
    (hw : ‖w‖ ≤ ‖q‖) (n : ℕ) :
    ‖-(q ^ (6 * n + k)) * (1 - z)⁻¹ * (1 - w)⁻¹‖ ≤
      ((1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹) * (‖q‖ ^ 6) ^ n := by
  rw [norm_mul, norm_mul, norm_neg, norm_pow]
  have h1 := norm_inv_fac_le hq hz
  have h2 := norm_inv_fac_le hq hw
  have hk : ‖q‖ ^ (6 * n + k) ≤ (‖q‖ ^ 6) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
  have hpos : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖q‖ ^ (6 * n + k) * ‖(1 - z)⁻¹‖ * ‖(1 - w)⁻¹‖
      ≤ (‖q‖ ^ 6) ^ n * (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹ := by
        gcongr
    _ = ((1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹) * (‖q‖ ^ 6) ^ n := by ring

lemma summable_B (q : ℂ) (hq : ‖q‖ < 1) : Summable (B q) := by
  refine summable_of_ratio_geom (B q) (K := (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹)
    (ρ := ‖q‖ ^ 6) (by positivity) (pow_lt_one₀ (norm_nonneg _) hq (by norm_num)) ?_
  intro n
  rw [B_succ q hq n, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ratio_bound hq 1 (fac4_norm hq n) (fac2_norm hq n) n) (norm_nonneg _)

lemma summable_C (q : ℂ) (hq : ‖q‖ < 1) : Summable (C q) := by
  refine summable_of_ratio_geom (C q) (K := (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹)
    (ρ := ‖q‖ ^ 6) (by positivity) (pow_lt_one₀ (norm_nonneg _) hq (by norm_num)) ?_
  intro n
  rw [C_succ q hq n, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ratio_bound hq 7 (fac4_norm hq n) (fac2_norm hq (n + 1)) n) (norm_nonneg _)

/-- The left sides of (11.2.7) and (11.2.6) agree (printed p. 253). -/
theorem lhs7_eq_lhs6 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, A q n) = ∑' n : ℕ, B q n := by
  have hB := summable_B q hq
  have hC := summable_C q hq
  -- shifted correction `D 0 = 0`, `D (n+1) = C n`
  set D : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun m => C q m) with hD
  have hDs : Summable D := by
    rw [← summable_nat_add_iff 1]
    simpa [hD] using hC
  have hDt : (∑' n, D n) = ∑' n, C q n := by
    rw [hDs.tsum_eq_zero_add]
    simp [hD]
  have hAeq : A q = fun n => B q n + D n - C q n := by
    funext n
    cases n with
    | zero => simp [hD, A_zero q hq]
    | succ m => simp [hD, A_succ q hq m]
  rw [hAeq, (hB.add hDs).tsum_sub hC, hB.tsum_add hDs, hDt]
  ring

/-! Euler-product expansion and the common finite coefficient identity. -/
open RNotes.PartII.Chapter01
open scoped BigOperators

private abbrev tri1122 (n : ℕ) : ℕ := RNotesQseries.triangular n
private abbrev back1122 (n : ℕ) : ℕ := Entry_1_6_1.backwardTriangular n
private noncomputable def invP1122 (q : ℂ) (n : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q n)⁻¹

private lemma invP_step1122 (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * invP1122 q (n + 1) = invP1122 q n := by
  have hn := finiteEulerPochhammer_ne_zero q hq n
  have hs := finiteEulerPochhammer_ne_zero q hq (n + 1)
  have hfac : 1 - q ^ (n + 1) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  unfold invP1122
  rw [Upstream.finiteQPoch_succ, ← pow_succ']
  rw [mul_inv_rev]
  field_simp [hn, hfac]

private noncomputable def d1122 (q : ℂ) (i : ℕ) : ℂ :=
  if i % 2 = 0 then
    (-1 : ℂ) ^ (i / 2) * q ^ ((i / 2) * (i / 2 - 1)) *
      invP1122 (q ^ 2) (i / 2)
  else 0

private lemma d_even1122 (q : ℂ) (n : ℕ) :
    d1122 q (2 * n) =
      (-1 : ℂ) ^ n * q ^ (n * (n - 1)) * invP1122 (q ^ 2) n := by
  have h₁ : 2 * n % 2 = 0 := by omega
  have h₂ : 2 * n / 2 = n := by omega
  simp only [d1122, h₁, if_true, h₂]

private lemma d_odd1122 (q : ℂ) (n : ℕ) : d1122 q (2 * n + 1) = 0 := by
  unfold d1122
  rw [if_neg (by omega : ¬ (2 * n + 1) % 2 = 0)]

private lemma d_zero1122 (q : ℂ) : d1122 q 0 = 1 := by
  simp [d1122, invP1122, Upstream.finiteQPoch_zero]

private lemma d_step1122 (q : ℂ) (hq : ‖q‖ < 1) (i : ℕ) :
    (1 - q ^ (i + 2)) * d1122 q (i + 2) = -q ^ i * d1122 q i := by
  by_cases hi : i % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = 2 * n := ⟨i / 2, by omega⟩
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, d_even1122, d_even1122]
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hh := invP_step1122 (q ^ 2) hq2 n
    have he : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
      cases n <;> simp <;> ring
    rw [he, pow_add, pow_succ (-1 : ℂ),
      show q ^ (2 * (n + 1)) = (q ^ 2) ^ (n + 1) by rw [pow_mul]]
    calc
      _ = (-1 : ℂ) ^ n * (-1) * q ^ (n * (n - 1)) * q ^ (2 * n) *
          ((1 - (q ^ 2) ^ (n + 1)) * invP1122 (q ^ 2) (n + 1)) := by ring
      _ = _ := by rw [hh]; ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = 2 * n + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, d_odd1122, d_odd1122]
    ring

private noncomputable def conv1122 (q : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), d1122 q i * invP1122 q (k - i)

private lemma conv_step1122 (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - q ^ (k + 2)) * conv1122 q (k + 2) =
      conv1122 q (k + 1) - q ^ k * conv1122 q k := by
  let F : ℕ → ℂ := fun i =>
    d1122 q i * ((1 - q ^ (k + 2 - i)) * invP1122 q (k + 2 - i))
  let J : ℕ → ℂ := fun i =>
    (1 - q ^ i) * d1122 q i * q ^ (k + 2 - i) * invP1122 q (k + 2 - i)
  have hsplit :
      (1 - q ^ (k + 2)) * conv1122 q (k + 2) =
        (∑ i ∈ Finset.range (k + 2 + 1), F i) +
          ∑ i ∈ Finset.range (k + 2 + 1), J i := by
    unfold conv1122
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k + 2 := by
      have := Finset.mem_range.mp hi
      omega
    have he : q ^ (k + 2) = q ^ i * q ^ (k + 2 - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    dsimp [F, J]
    rw [he]
    ring
  have hF : (∑ i ∈ Finset.range (k + 2 + 1), F i) =
      conv1122 q (k + 1) := by
    rw [Finset.sum_range_succ]
    have hz : F (k + 2) = 0 := by simp [F]
    rw [hz, add_zero]
    unfold conv1122
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k + 1 := by
      have := Finset.mem_range.mp hi
      omega
    dsimp [F]
    rw [show k + 2 - i = (k + 1 - i) + 1 by omega, invP_step1122 q hq]
  have hJ : (∑ i ∈ Finset.range (k + 2 + 1), J i) =
      -q ^ k * conv1122 q k := by
    rw [Finset.sum_range_succ' J (k + 2)]
    rw [Finset.sum_range_succ' (fun i => J (i + 1)) (k + 1)]
    have h0 : J 0 = 0 := by simp [J]
    have h1 : J 1 = 0 := by
      have hh := d_odd1122 q 0
      norm_num at hh
      simp [J, hh]
    simp only [h0, h1, add_zero, zero_add]
    unfold conv1122
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    dsimp [J]
    rw [show i + 1 + 1 = i + 2 by omega, d_step1122 q hq,
      show k + 2 - (i + 2) = k - i by omega]
    have he : q ^ i * q ^ (k - i) = q ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    calc
      _ = -(q ^ i * q ^ (k - i)) * (d1122 q i * invP1122 q (k - i)) := by ring
      _ = _ := by rw [he]
  rw [hsplit, hF, hJ]
  ring

private lemma back_succ1122 (k : ℕ) : back1122 (k + 1) = back1122 k + k := by
  have h₁ := Entry_1_6_1.backwardTriangular_add k
  have h₂ := Entry_1_6_1.backwardTriangular_add (k + 1)
  rw [RNotesQseries.triangular_succ] at h₂
  change Entry_1_6_1.backwardTriangular (k + 1) =
    Entry_1_6_1.backwardTriangular k + k
  omega

private lemma conv_eval1122 (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    conv1122 q k = q ^ back1122 k * invP1122 q k := by
  let V : ℕ → ℂ := fun n => q ^ back1122 n * invP1122 q n
  have hV (n : ℕ) : (1 - q ^ (n + 1)) * V (n + 1) = q ^ n * V n := by
    dsimp [V]
    rw [back_succ1122, pow_add]
    calc
      _ = q ^ n * q ^ back1122 n *
          ((1 - q ^ (n + 1)) * invP1122 q (n + 1)) := by ring
      _ = _ := by rw [invP_step1122 q hq]; ring
  have hpair : ∀ n : ℕ, conv1122 q n = V n ∧ conv1122 q (n + 1) = V (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h1 : d1122 q 1 = 0 := by simpa using d_odd1122 q 0
      constructor
      · simp [conv1122, V, Entry_1_6_1.backwardTriangular, d_zero1122]
      · simp [conv1122, V, Entry_1_6_1.backwardTriangular, Finset.sum_range_succ,
          d_zero1122, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hh := conv_step1122 q hq n
      rw [ih.1, ih.2] at hh
      have hv := hV n
      have hv' := hV (n + 1)
      have hn : (1 : ℂ) - q ^ (n + 2) ≠ 0 := by
        apply one_sub_ne_zero_of_norm_lt
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
      apply mul_left_cancel₀ hn
      calc
        _ = V (n + 1) - q ^ n * V n := hh
        _ = q ^ (n + 1) * V (n + 1) := by rw [← hv]; ring
        _ = _ := hv'.symm
  exact (hpair k).1

private noncomputable def ker1122 (q : ℂ) (s : ℕ) (p : ℕ × ℕ) : ℂ :=
  d1122 q p.1 * invP1122 q p.2 *
    q ^ (tri1122 (p.1 + p.2) + s * (p.1 + p.2))

private lemma ker_sum1122 (q : ℂ) (hq : ‖q‖ < 1) (s : ℕ) :
    Summable (ker1122 q s) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨D, hD⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q ^ 2) (q ^ 2) hq2 (eulerPochhammerInfinity_ne_zero _ hq2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hd (i : ℕ) : ‖d1122 q i‖ ≤ D := by
    unfold d1122
    split
    · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      change ‖q‖ ^ (i / 2 * (i / 2 - 1)) *
        ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) (i / 2))⁻¹‖ ≤ D
      calc
        _ ≤ 1 * D := mul_le_mul (pow_le_one₀ (norm_nonneg _) hq.le)
          (hD _) (norm_nonneg _) (by norm_num)
        _ = D := one_mul D
    · simpa using hD0
  have hs := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmajor : Summable (fun p : ℕ × ℕ => D * ‖q‖ ^ p.1 * (C * ‖q‖ ^ p.2)) :=
    (hs.mul_left D).mul_of_nonneg (hs.mul_left C)
      (fun _ => by positivity) (fun _ => by positivity)
  apply hmajor.of_norm_bounded
  rintro ⟨i, m⟩
  have he : i + m ≤ tri1122 (i + m) + s * (i + m) := by
    change i + m ≤ RNotesQseries.triangular (i + m) + s * (i + m)
    have htri := Entry_1_6_1.backwardTriangular_add (i + m)
    omega
  have hp : ‖q‖ ^ (tri1122 (i + m) + s * (i + m)) ≤ ‖q‖ ^ i * ‖q‖ ^ m := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le he
  have hm : ‖invP1122 q m‖ ≤ C := hC m
  rw [ker1122, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ D * C * (‖q‖ ^ i * ‖q‖ ^ m) := by
      exact mul_le_mul (mul_le_mul (hd i) hm (norm_nonneg _) hD0)
        hp (pow_nonneg (norm_nonneg q) _) (mul_nonneg hD0 hC0)
    _ = _ := by ring

private lemma row_even1122 (q : ℂ) (hq : ‖q‖ < 1) (s n : ℕ) :
    (∑' m : ℕ, ker1122 q s (2 * n, m)) =
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) *
        invP1122 (q ^ 2) n *
        qPochhammerInfinity (-q * q ^ (2 * n + s)) q := by
  let U := (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) * invP1122 (q ^ 2) n
  have hterm (m : ℕ) :
      ker1122 q s (2 * n, m) =
        U * Entry_1_4_6.eulerParameterTerm q (q ^ (2 * n + s)) m := by
    have hnat : n * (n - 1) + n = n ^ 2 := by
      cases n <;> simp <;> ring
    have hpow :
        n * (n - 1) + (tri1122 (2 * n + m) + s * (2 * n + m)) =
          (3 * n ^ 2 + 2 * s * n) + ((2 * n + s) * m + tri1122 m) := by
      simp only [tri1122]
      rw [Entry_1_7_1.triangular_add (2 * n) m, Entry_1_7_2.triangular_even n]
      nlinarith [hnat]
    dsimp [ker1122, U, Entry_1_4_6.eulerParameterTerm]
    rw [d_even1122]
    unfold invP1122
    rw [← pow_mul]
    calc
      _ = (-1 : ℂ) ^ n * q ^ (n * (n - 1) +
          (tri1122 (2 * n + m) + s * (2 * n + m))) *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ *
          (Upstream.finiteQPoch q q m)⁻¹ := by rw [pow_add]; ring
      _ = _ := by rw [hpow]; simp only [pow_add]; ring
  rw [tsum_congr hterm, tsum_mul_left]
  change U * Entry_1_4_6.eulerParameterSeries q (q ^ (2 * n + s)) = _
  rw [Entry_1_4_6.eulerParameterSeries_eq_product _ _ hq]
  rw [show -(q ^ (2 * n + s)) * q = -q * q ^ (2 * n + s) by ring]

private lemma master1122 (q : ℂ) (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) *
        invP1122 (q ^ 2) n * qPochhammerInfinity (-q * q ^ (2 * n + s)) q) =
      ∑' k : ℕ, q ^ (k ^ 2 + s * k) * invP1122 q k := by
  have hs := ker_sum1122 q hq s
  let row : ℕ → ℂ := fun i => ∑' m : ℕ, ker1122 q s (i, m)
  have hrow : HasSum row (∑' p : ℕ × ℕ, ker1122 q s p) :=
    hs.hasSum.prod_fiberwise fun i => (hs.prod_factor i).hasSum
  have heven : Summable (fun n : ℕ => row (2 * n)) :=
    hrow.summable.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun n : ℕ => row (2 * n + 1)) :=
    hrow.summable.comp_injective (fun _ _ h => by omega)
  have hzero (n : ℕ) : row (2 * n + 1) = 0 := by
    simp [row, ker1122, d_odd1122]
  have hparity := tsum_even_add_odd (f := row) heven hodd
  rw [tsum_congr hzero, tsum_zero, add_zero] at hparity
  have hdiag (k : ℕ) :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ker1122 q s p) =
        q ^ (tri1122 k + s * k) * conv1122 q k := by
    unfold conv1122
    rw [Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    dsimp [ker1122]
    rw [Nat.add_sub_of_le hi']
    ring
  calc
    _ = ∑' n : ℕ, row (2 * n) := tsum_congr fun n => (row_even1122 q hq s n).symm
    _ = ∑' i : ℕ, row i := hparity
    _ = ∑' p : ℕ × ℕ, ker1122 q s p := hrow.tsum_eq
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ker1122 q s p :=
      Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hs
    _ = _ := by
      apply tsum_congr
      intro k
      rw [hdiag, conv_eval1122 q hq, ← mul_assoc, ← pow_add]
      have hback := Entry_1_6_1.backwardTriangular_add k
      have htri := RNotesQseries.two_mul_triangular k
      have he : tri1122 k + s * k + back1122 k = k ^ 2 + s * k := by
        nlinarith
      rw [he]

private lemma poch_bridge1122 (a q : ℂ) (n : ℕ) :
    poch a q n = Upstream.finiteQPoch a q n :=
  (finiteQPoch_eq_prod_range a q n).symm

private lemma den_even1122 (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n * Upstream.finiteQPoch (-q) q (2 * n) =
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n * Upstream.finiteQPoch (-q) (q ^ 2) n := by
  rw [RNotes.finiteQPoch_even_odd]
  rw [show -q * q = -(q ^ 2) by ring]
  have h := finiteQPoch_mul_neg (q ^ 2) (q ^ 2) n
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  rw [← h]
  ring

private lemma den_odd1122 (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n * Upstream.finiteQPoch (-q) q (2 * n + 1) =
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n * Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) := by
  rw [Upstream.finiteQPoch_succ (-q) q (2 * n),
    Upstream.finiteQPoch_succ (-q) (q ^ 2) n]
  rw [show q ^ (2 * n) = (q ^ 2) ^ n by rw [pow_mul]]
  calc
    _ = (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        Upstream.finiteQPoch (-q) q (2 * n)) * (1 - -q * (q ^ 2) ^ n) := by ring
    _ = _ := by rw [den_even1122]; ring

private lemma cleared_term1122 (q : ℂ) (hq : ‖q‖ < 1) (n s : ℕ)
    (hs : s = 0 ∨ s = 1) :
    qPochhammerInfinity (-q) q *
      ((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) /
        (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) (n + s))) =
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) *
        invP1122 (q ^ 2) n *
        qPochhammerInfinity (-q * q ^ (2 * n + s)) q := by
  have hd : Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-q) q (2 * n + s) =
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n * Upstream.finiteQPoch (-q) (q ^ 2) (n + s) := by
    rcases hs with rfl | rfl
    · simpa using den_even1122 q n
    · exact den_odd1122 q n
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have h2 := finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq (2 * n + s)
  rw [qPochhammerInfinity_eq_finite_mul_shift (-q) q hq (2 * n + s),
    poch_bridge1122, poch_bridge1122, ← hd]
  unfold invP1122
  field_simp [h1, h2] <;> ring

private lemma cleared_series1122 (q : ℂ) (hq : ‖q‖ < 1) (s : ℕ)
    (hs : s = 0 ∨ s = 1) :
    qPochhammerInfinity (-q) q *
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * s * n) /
        (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) (n + s))) =
      ∑' k : ℕ, q ^ (k ^ 2 + s * k) * invP1122 q k := by
  rw [← tsum_mul_left]
  exact (tsum_congr fun n => cleared_term1122 q hq n s hs).trans (master1122 q hq s)

/-- (11.2.5). -/
theorem entry_11_2_2_part01 (q : ℂ) : part01 q := by
  intro hq
  change ‖q‖ < 1 at hq
  have hP := qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
    (finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)
  have h := cleared_series1122 q hq 0 (Or.inl rfl)
  simp only [Nat.mul_zero, zero_mul, Nat.add_zero] at h
  unfold G
  apply (eq_div_iff hP).mpr
  rw [mul_comm]
  refine h.trans (tsum_congr fun k => ?_)
  rw [poch_bridge1122, div_eq_mul_inv, invP1122]

/-- (11.2.6). -/
theorem entry_11_2_2_part02 (q : ℂ) : part02 q := by
  intro hq
  change ‖q‖ < 1 at hq
  have hP := qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
    (finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)
  have h := cleared_series1122 q hq 1 (Or.inr rfl)
  simp only [Nat.mul_one, Nat.one_mul] at h
  have hA : qPochhammerInfinity (-q) q * (∑' n : ℕ, A q n) = H q := by
    unfold A H
    refine h.trans (tsum_congr fun k => ?_)
    rw [poch_bridge1122, div_eq_mul_inv, invP1122]
  rw [lhs7_eq_lhs6 q hq] at hA
  change (∑' n : ℕ, B q n) = H q / qPochhammerInfinity (-q) q
  exact (eq_div_iff hP).mpr (by simpa only [mul_comm] using hA)

/-- (11.2.7), derived from (11.2.6) by the telescoping argument of p. 253. -/
theorem entry_11_2_2_part03 (q : ℂ) : part03 q := by
  intro hq
  have h6 := entry_11_2_2_part02 q hq
  have := lhs7_eq_lhs6 q hq
  simp only [A, B] at this
  rw [this]
  exact h6

end RNotes.PartI.Chapter11.Entry_11_2_2


