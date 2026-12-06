-- Prove2me | Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
-- name    : RNotes_PartII_Chapter07_EulerExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:16.944318+00:00
-- url     : https://prove2.me/theorems/041540f8-fe2f-50e8-8686-b62d032b5a13
-- title:
--   Lost Notebook formalization support module PartII.Chapter07.EulerExpansion
-- statement:
--   Support module `RNotes.PartII.Chapter07.EulerExpansion` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter07.EulerExpansion of the rnote repository at 10f18208.

import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Euler's expansion of `(zq;q)_∞` (Andrews--Berndt (1.2.4))

For `‖q‖ < 1` and every complex `z`,

    sum_{n>=0} (-1)^n q^{n(n+1)/2} z^n / (q;q)_n = (zq;q)_∞.

Proof: the series `E` satisfies `E z = (1 - z q) E (z q)`; iterating gives
`E z = (zq;q)_N E (z q^N)`, and `E (z q^N) → E 0 = 1`.
-/

namespace RNotes.PartII.Chapter07.EulerExpansion

open RNotes
open Filter
open scoped BigOperators Topology

noncomputable section

/-- A term of Euler's expansion. -/
def eTerm (q z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * z ^ n /
    Upstream.finiteQPoch q q n

/-- Euler's series. -/
def eSeries (q z : ℂ) : ℂ := ∑' n : ℕ, eTerm q z n

theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

/-- Uniform bound on `1/(q;q)_n`. -/
theorem inv_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq (eulerPochhammerInfinity_ne_zero q hq)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem summable_tri (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => K ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by
  have := Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq
  refine this.congr (fun n => ?_)
  simp [RNotesQseries.triangular, norm_pow]

theorem eTerm_norm_le (q z : ℂ) (C : ℝ) (hC : ∀ n : ℕ, ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤ C)
    (n : ℕ) : ‖eTerm q z n‖ ≤ C * (‖z‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by
  rw [eTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  simp only [norm_neg, norm_one, one_pow, one_mul]
  have := hC n
  calc ‖q‖ ^ (n * (n + 1) / 2) * ‖z‖ ^ n * ‖(Upstream.finiteQPoch q q n)⁻¹‖
      ≤ ‖q‖ ^ (n * (n + 1) / 2) * ‖z‖ ^ n * C :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem summable_eTerm (q z : ℂ) (hq : ‖q‖ < 1) : Summable (eTerm q z) := by
  obtain ⟨C, hC0, hC⟩ := inv_bound q hq
  exact Summable.of_norm_bounded ((summable_tri ‖z‖ q (norm_nonneg _) hq).mul_left C)
    (eTerm_norm_le q z C hC)

/-- The functional equation `E z = (1 - z q) E (z q)`. -/
theorem eSeries_functional (q z : ℂ) (hq : ‖q‖ < 1) :
    eSeries q z = (1 - z * q) * eSeries q (z * q) := by
  have hs := summable_eTerm q z hq
  have hs' := summable_eTerm q (z * q) hq
  -- E z - E (zq) = - z q E (zq)
  have hdiff : eSeries q z - eSeries q (z * q) = -(z * q) * eSeries q (z * q) := by
    unfold eSeries
    rw [← hs.tsum_sub hs']
    have hsd := hs.sub hs'
    rw [hsd.tsum_eq_zero_add]
    have h0 : eTerm q z 0 - eTerm q (z * q) 0 = 0 := by simp [eTerm]
    rw [h0, zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hne := finiteEulerPochhammer_ne_zero q hq n
    unfold eTerm
    rw [Upstream.finiteQPoch_succ, tri_succ]
    have hfac : (1 : ℂ) - q * q ^ n = 1 - q ^ (n + 1) := by ring
    rw [hfac]
    by_cases h1 : (1 : ℂ) - q ^ (n + 1) = 0
    · -- impossible since ‖q‖ < 1
      exfalso
      have : ‖q ^ (n + 1)‖ = 1 := by
        rw [show q ^ (n + 1) = 1 by linear_combination -h1]; simp
      rw [norm_pow] at this
      have h3 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
    field_simp
    ring
  linear_combination hdiff

theorem eSeries_iterate (q z : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    eSeries q z = Upstream.finiteQPoch (z * q) q N * eSeries q (z * q ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, eSeries_functional q (z * q ^ N) hq, Upstream.finiteQPoch_succ]
    rw [show z * q ^ N * q = z * q ^ (N + 1) by ring]
    ring

/-- Continuity at zero: `‖E v - 1‖ ≤ ‖v‖ K` for `‖v‖ ≤ 1`. -/
theorem eSeries_near_zero (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, ∀ v : ℂ, ‖v‖ ≤ 1 → ‖eSeries q v - 1‖ ≤ ‖v‖ * K := by
  obtain ⟨C, hC0, hC⟩ := inv_bound q hq
  have hsum := summable_tri 1 q zero_le_one hq
  have hsum1 : Summable (fun n : ℕ => C * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2)) := by
    have := (summable_nat_add_iff 1).mpr hsum
    exact (this.mul_left C).congr (fun n => by simp)
  refine ⟨∑' n : ℕ, C * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2), fun v hv => ?_⟩
  have hs := summable_eTerm q v hq
  have hsplit : eSeries q v - 1 = ∑' n : ℕ, eTerm q v (n + 1) := by
    unfold eSeries
    rw [hs.tsum_eq_zero_add]
    simp [eTerm]
  rw [hsplit, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ => eTerm q v (n + 1)) := (summable_nat_add_iff 1).mpr hs
  refine tsum_of_norm_bounded (hsum1.mul_left ‖v‖).hasSum (fun n => ?_)
  calc ‖eTerm q v (n + 1)‖ ≤ C * (‖v‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2)) :=
        eTerm_norm_le q v C hC (n + 1)
    _ ≤ ‖v‖ * (C * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2)) := by
        have : ‖v‖ ^ (n + 1) ≤ ‖v‖ := by
          rw [pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
        have h2 : 0 ≤ C * ‖q‖ ^ ((n + 1) * (n + 1 + 1) / 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this h2]

theorem tendsto_eSeries_qpow (q z : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => eSeries q (z * q ^ N)) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := eSeries_near_zero q hq
  have hv : Tendsto (fun N : ℕ => z * q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z
  have hvn : Tendsto (fun N : ℕ => ‖z * q ^ N‖) atTop (𝓝 0) := by
    simpa using hv.norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ N : ℕ in atTop, ‖z * q ^ N‖ ≤ 1 :=
    hvn.eventually (ge_mem_nhds (by norm_num))
  have hbound : Tendsto (fun N : ℕ => ‖z * q ^ N‖ * K) atTop (𝓝 0) := by
    simpa using hvn.mul_const K
  apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) _ hbound
  filter_upwards [hev] with N hN
  exact hK _ hN

/-- **Euler's identity (1.2.4).** -/
theorem eSeries_eq (q z : ℂ) (hq : ‖q‖ < 1) :
    eSeries q z = qPochhammerInfinity (z * q) q := by
  have h1 : Tendsto (fun N : ℕ => Upstream.finiteQPoch (z * q) q N * eSeries q (z * q ^ N))
      atTop (𝓝 (qPochhammerInfinity (z * q) q * 1)) :=
    (tendsto_finiteQPoch_atTop (z * q) q hq).mul (tendsto_eSeries_qpow q z hq)
  rw [mul_one] at h1
  have h2 : Tendsto (fun N : ℕ => Upstream.finiteQPoch (z * q) q N * eSeries q (z * q ^ N))
      atTop (𝓝 (eSeries q z)) := by
    have : (fun N : ℕ => Upstream.finiteQPoch (z * q) q N * eSeries q (z * q ^ N)) =
        fun _ => eSeries q z := funext fun N => (eSeries_iterate q z hq N).symm
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h1

end

end RNotes.PartII.Chapter07.EulerExpansion


