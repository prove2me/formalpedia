-- Prove2me | Definitions.hex_c4.hex_c5.Def_RNotes_P2M_PartI_entry_6_3_1_iv
-- name    : RNotes_P2M_PartI_entry_6_3_1_iv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:31:35.592482+00:00
-- url     : https://prove2.me/theorems/c4c5963d-c18a-55a7-b2ff-078f91d87a2b
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_3_1_iv
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_3_1_iv` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_3_1_iv of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_3_1_iv`

Title: Three-term relation for g.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (iv).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators

private lemma iv_pon (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (n : ℕ) :
    qPoch q q n * qPoch (-b * q) q n ≠ 0 := by
  have hq' (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 := by
    intro h
    have he : q ^ (k + 1) = 1 := by linear_combination -h
    have hn : ‖q‖ ^ (k + 1) < 1 := by
      rw [pow_succ]
      have hh : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (norm_nonneg q)]
    rw [← norm_pow, he, norm_one] at hn
    exact (lt_irrefl _ hn)
  unfold qPoch
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    simpa [pow_succ, mul_comm] using hq' k
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hb k

private lemma iv_step (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (n : ℕ) :
    ch6Term 0 b l q (n+1) =
      (l * q ^ n * q ^ (n+1) / ((1-q^(n+1))*(1+b*q^(n+1)))) *
        ch6Term 0 b l q n := by
  have htri : (n+1)*(n+1+1)/2 = n*(n+1)/2+(n+1) := by
    have he : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
    omega
  have hq' : 1 - q ^ (n+1) ≠ 0 := by
    intro h
    have hh := iv_pon b q hq hb (n+1)
    apply hh
    unfold qPoch
    rw [Finset.prod_range_succ]
    have hz : 1-q*q^n = 0 := by simpa [pow_succ, mul_comm] using h
    rw [hz, mul_zero, zero_mul]
  unfold ch6Term qPoch
  rw [htri, pow_add]
  simp only [Finset.prod_range_succ, zero_add]
  rw [show q * q^n = q^(n+1) by rw [pow_succ, mul_comm]]
  rw [show -b*q*q^n = -(b*q^(n+1)) by rw [pow_succ]; ring]
  rw [sub_neg_eq_add]
  have hd := iv_pon b q hq hb n
  unfold qPoch at hd
  field_simp [hq', hb n, mul_ne_zero_iff, hd]
  <;> ring

private lemma iv_sum (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term 0 b l q) := by
  have hp : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hs : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hp.mul (tendsto_const_nhds (x := q))
  have hlim : Tendsto
      (fun n : ℕ => l*q^n*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1))))
      atTop (𝓝 0) := by
    have hn := (tendsto_const_nhds (x := l)).mul hp |>.mul hs
    have hd := ((tendsto_const_nhds (x := (1:ℂ))).sub hs).mul
      ((tendsto_const_nhds (x := (1:ℂ))).add
        ((tendsto_const_nhds (x := b)).mul hs))
    have hh := hn.div hd (by simp)
    change Tendsto
      (fun n : ℕ => l*q^n*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1))))
      atTop (𝓝 ((l * 0 * 0) / ((1 - 0) * (1 + b * 0)))) at hh
    simpa using hh
  apply summable_of_ratio_norm_eventually_le (r := (1:ℝ)/2) (by norm_num)
  have hnorm : Tendsto
      (fun n : ℕ => ‖l*q^n*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1)))‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hlim.norm
  have hh : ∀ᶠ n : ℕ in atTop,
      ‖l*q^n*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1)))‖ < (1:ℝ)/2 :=
    hnorm.eventually (gt_mem_nhds (show (0:ℝ) < (1:ℝ)/2 by norm_num))
  filter_upwards [hh] with n hn
  rw [iv_step b l q hq hb n, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

private lemma iv_scale (b l q c : ℂ) (n : ℕ) :
    ch6Term 0 b (l*c) q n = c^n * ch6Term 0 b l q n := by
  unfold ch6Term
  simp only [zero_add]
  rw [show (∏ k ∈ Finset.range n, l*c*q^k) =
      c^n * (∏ k ∈ Finset.range n, l*q^k) by
    calc
      _ = ∏ k ∈ Finset.range n, (c*(l*q^k)) := by
        apply Finset.prod_congr rfl
        intro k hk
        ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp]
  ring

theorem entry_6_3_1_iv (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term 0 b l q) ∧
    ch6G 0 b l q = (1 - b) * ch6G 0 b (l * q) q + (b + l * q) * ch6G 0 b (l * q ^ 2) q := by
  have ht := iv_sum b l q hq hb
  have hu := iv_sum b (l*q) q hq hb
  have hv := iv_sum b (l*q^2) q hq hb
  refine ⟨ht, ?_⟩
  let d : ℕ → ℂ := fun n => ch6Term 0 b l q n -
    (1-b)*ch6Term 0 b (l*q) q n - b*ch6Term 0 b (l*q^2) q n
  have hd0 : d 0 = 0 := by
    simp [d, ch6Term, qPoch]
    <;> ring
  have hdS (n : ℕ) : d (n+1) = l*q*ch6Term 0 b (l*q^2) q n := by
    dsimp [d]
    rw [iv_scale, iv_scale, iv_scale]
    rw [iv_step b l q hq hb n]
    have h1 : 1-q^(n+1) ≠ 0 := by
      intro h
      apply iv_pon b q hq hb (n+1)
      unfold qPoch
      rw [Finset.prod_range_succ]
      have hz : 1-q*q^n = 0 := by simpa [pow_succ, mul_comm] using h
      rw [hz, mul_zero, zero_mul]
    have hpow (m : ℕ) : (q^2)^m = (q^m)^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
    rw [hpow (n+1), hpow n]
    have h1' : 1 - q^n*q ≠ 0 := by simpa only [pow_succ] using h1
    have h2' : 1 + b*(q^n*q) ≠ 0 := by simpa only [pow_succ] using hb n
    simp only [pow_succ q n]
    generalize hx : q^n = x at h1' h2' ⊢
    let D : ℂ := (1-x*q)*(1+b*(x*q))
    have hD : D ≠ 0 := mul_ne_zero h1' h2'
    have hcancel : D * (l*x*(x*q)/D) = l*x*(x*q) := by
      rw [mul_comm, div_mul_cancel₀ _ hD]
    change (l*x*(x*q)/D)*ch6Term 0 b l q n -
      (1-b)*((x*q)*((l*x*(x*q)/D)*ch6Term 0 b l q n)) -
      b*((x*q)^2*((l*x*(x*q)/D)*ch6Term 0 b l q n)) =
      l*q*(x^2*ch6Term 0 b l q n)
    calc
      _ = D * (l*x*(x*q)/D) * ch6Term 0 b l q n := by
        dsimp only [D]
        ring
      _ = _ := by
        rw [hcancel]
        ring
  have hshift : Summable (fun n => d (n+1)) := by
    simpa only [hdS] using hv.mul_left (l*q)
  have hds : (∑' n, d n) = l*q*(∑' n, ch6Term 0 b (l*q^2) q n) := by
    rw [tsum_eq_zero_add' hshift, hd0, zero_add]
    simp only [hdS, tsum_mul_left]
  unfold ch6G
  have hds' : (∑' n, ch6Term 0 b l q n) -
    (∑' n, (1-b)*ch6Term 0 b (l*q) q n) -
    (∑' n, b*ch6Term 0 b (l*q^2) q n) =
      l*q*(∑' n, ch6Term 0 b (l*q^2) q n) := by
    simpa only [d, (ht.sub (hu.mul_left (1-b))).tsum_sub (hv.mul_left b), ht.tsum_sub (hu.mul_left (1-b))] using hds
  rw [tsum_mul_left, tsum_mul_left] at hds'
  linear_combination hds'
end RamanujanLostNotebook.PartI


