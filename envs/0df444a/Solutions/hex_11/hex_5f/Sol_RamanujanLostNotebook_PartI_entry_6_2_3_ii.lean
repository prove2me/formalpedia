-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_3_ii
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:15:37.44606+00:00
-- url     : https://prove2.me/submissions/964c8897-254d-432b-b718-fd529a9284ac

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_3_ii`

Title: Two-step ratio recurrence.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.3, p. 148, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators

private theorem e623ii_tri (n : ℕ) :
    (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  omega

private theorem e623ii_step (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = qPoch x q n * (1-x*q^n) := by
  simp only [qPoch, Finset.prod_range_succ]

private theorem e623ii_front (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = (1-x)*qPoch (x*q) q n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [e623ii_step x q (n+1), ih, e623ii_step (x*q) q n, pow_succ]
    ring

private theorem e623ii_ne (x q : ℂ)
    (h : ∀ k : ℕ, 1-x*q^k ≠ 0) (n : ℕ) : qPoch x q n ≠ 0 := by
  unfold qPoch
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => h k)

private theorem e623ii_qne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch q q n ≠ 0 := by
  apply e623ii_ne
  intro k
  apply sub_ne_zero.mpr
  intro h
  have hh : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [pow_succ', ← h, norm_one] at hh
  exact (lt_irrefl 1) hh

private theorem e623ii_bne (b q : ℂ)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    qPoch (-b*q) q n ≠ 0 := by
  apply e623ii_ne
  intro k
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem e623ii_term (a b q : ℂ) (n : ℕ) :
    ch6Term a b 0 q n =
      a^n*q^(n*(n+1)/2)/(qPoch q q n*qPoch (-b*q) q n) := by
  simp [ch6Term]

private theorem e623ii_sum (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    Summable (ch6Term a b 0 q) := by
  let g : ℕ → ℂ := fun n => a*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1)))
  have hrec (n : ℕ) : ch6Term a b 0 q (n+1) = ch6Term a b 0 q n * g n := by
    have hqf : 1-q^(n+1) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have hh : ‖q^(n+1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [← he, norm_one] at hh
      exact (lt_irrefl 1) hh
    rw [e623ii_term, e623ii_term, e623ii_tri, pow_add, pow_succ a,
      e623ii_step q q n, e623ii_step (-b*q) q n]
    unfold g
    rw [show q*q^n=q^(n+1) by rw [pow_succ'],
      show 1-(-b*q)*q^n=1+b*q^(n+1) by rw [pow_succ]; ring]
    field_simp [e623ii_qne q hq n, e623ii_bne b q hb n, hqf, hb n] <;> ring
  have hp : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hg : Tendsto g atTop (𝓝 0) := by
    have ht := (hp.const_mul a).div
      ((tendsto_const_nhds.sub hp).mul
        (tendsto_const_nhds.add (hp.const_mul b)))
      (show (1-0:ℂ)*(1+b*0) ≠ 0 by simp)
    rw [show a*0/((1-0)*(1+b*0)) = (0 : ℂ) by simp] at ht
    exact ht
  have hev : ∀ᶠ n in atTop, ‖g n‖ ≤ 1/2 := by
    have ht := hg.norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  rw [hrec, norm_mul]
  calc
    _ ≤ ‖ch6Term a b 0 q n‖ * (1/2) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

private theorem e623ii_bshift (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    (1+b*q)*ch6G a b 0 q =
      ch6G a (b*q) 0 q + b*q*ch6G (a*q) (b*q) 0 q := by
  have hb' (k : ℕ) : 1+(b*q)*q^(k+1) ≠ 0 := by
    rw [show (b*q)*q^(k+1)=b*q^(k+1+1) by rw [pow_succ']; ring]
    exact hb (k+1)
  unfold ch6G
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (e623ii_sum a (b*q) q hq hb').tsum_add
      ((e623ii_sum (a*q) (b*q) q hq hb').mul_left (b*q))]
  apply tsum_congr
  intro n
  have hfront := e623ii_front (-b*q) q n
  rw [show 1-(-b*q)=1+b*q by ring,
    show (-b*q)*q=(-(b*q))*q by ring] at hfront
  have hend := e623ii_step (-b*q) q n
  rw [show 1-(-b*q)*q^n=1+b*q^(n+1) by rw [pow_succ]; ring] at hend
  have hr : (1+b*q)*qPoch (-(b*q)*q) q n =
      qPoch (-b*q) q n*(1+b*q^(n+1)) := hfront.symm.trans hend
  simp only [e623ii_term, mul_pow]
  rw [show b*q^(n+1)=b*q*q^n by rw [pow_succ]; ring] at hr
  set X := qPoch q q n
  set Y := qPoch (-b*q) q n
  set Z := qPoch (-(b*q)*q) q n
  change (1+b*q)*Z = Y*(1+b*q*q^n) at hr
  have hX0 : X ≠ 0 := e623ii_qne q hq n
  have hY0 : Y ≠ 0 := e623ii_bne b q hb n
  have hZ0 : Z ≠ 0 := e623ii_bne (b*q) q hb' n
  set t := q^(n*(n+1)/2)
  have hXZ : X*Z ≠ 0 := mul_ne_zero hX0 hZ0
  have hXY : X*Y ≠ 0 := mul_ne_zero hX0 hY0
  calc
    _ = a^n*t*(1+b*q*q^n)/(X*Z) := by
      apply (eq_div_iff hXZ).2
      rw [show (1+b*q)*(a^n*t/(X*Y))*(X*Z) =
          (a^n*t/(X*Y))*X*((1+b*q)*Z) by ring, hr]
      field_simp [hX0, hY0] <;> ring
    _ = _ := by ring

private theorem e623ii_ashift (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    (1+b*q)*(ch6G a b 0 q-ch6G (a*q) b 0 q) =
      a*q*ch6G (a*q) (b*q) 0 q := by
  have hb' (k : ℕ) : 1+(b*q)*q^(k+1) ≠ 0 := by
    rw [show (b*q)*q^(k+1)=b*q^(k+1+1) by rw [pow_succ']; ring]
    exact hb (k+1)
  have hs := e623ii_sum a b q hq hb
  have ht := e623ii_sum (a*q) b q hq hb
  unfold ch6G
  rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
  have hz : ch6Term a b 0 q 0-ch6Term (a*q) b 0 q 0=0 := by
    simp [e623ii_term,qPoch]
  rw [hz, zero_add, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hqf : 1-q^(n+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← he,norm_one] at hh
    exact (lt_irrefl 1) hh
  simp only [e623ii_term, e623ii_tri, pow_add, mul_pow]
  rw [e623ii_step q q n, e623ii_front (-b*q) q n]
  rw [show 1-(-b*q)=1+b*q by ring,
    show (-b*q)*q=(-(b*q))*q by ring,
    show q*q^n=q^(n+1) by rw [pow_succ']]
  have hb0 : 1+b*q ≠ 0 := by simpa using hb 0
  set X := qPoch q q n
  set Z := qPoch (-(b*q)*q) q n
  have hX0 : X ≠ 0 := e623ii_qne q hq n
  have hZ0 : Z ≠ 0 := e623ii_bne (b*q) q hb' n
  set t := q^(n*(n+1)/2)
  set W := q^(n+1)
  change 1-W ≠ 0 at hqf
  have hW' : W = q^n*q := by simp [W, pow_succ]
  simp only [pow_succ a]
  field_simp [hX0, hZ0, hb0, hqf] <;>
    (try rw [hW']) <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G (a * q) b 0 q ≠ 0) (hA : ch6G (a * q) (b * q) 0 q ≠ 0) (hD : 1 + b * q * ch6G (a * q ^ 2) (b * q) 0 q / ch6G (a * q) (b * q) 0 q ≠ 0) :
    Summable (ch6Term a b 0 q) ∧
    ch6G a b 0 q / ch6G (a * q) b 0 q =
      1 + a * q / (1 + b * q * ch6G (a * q ^ 2) (b * q) 0 q / ch6G (a * q) (b * q) 0 q) := by
  refine ⟨e623ii_sum a b q hq hb, ?_⟩
  have h1 := e623ii_ashift a b q hq hb
  have h2 := e623ii_bshift (a*q) b q hq hb
  rw [show a*q*q=a*q^2 by ring] at h2
  have he : (1+b*q*ch6G (a*q^2) (b*q) 0 q /
      ch6G (a*q) (b*q) 0 q) =
      ((1+b*q)*ch6G (a*q) b 0 q)/ch6G (a*q) (b*q) 0 q := by
    rw [h2, add_div, div_self hA]
  rw [he]
  have hb0 : 1+b*q ≠ 0 := by simpa using hb 0
  set X := ch6G a b 0 q
  set Y := ch6G (a*q) b 0 q
  set Z := ch6G (a*q) (b*q) 0 q
  change (1+b*q)*(X-Y) = a*q*Z at h1
  change Y ≠ 0 at hG
  have hYZ : (1+b*q)*Y ≠ 0 := mul_ne_zero hb0 hG
  rw [div_div_eq_mul_div]
  apply (div_eq_iff hG).2
  rw [add_mul, one_mul]
  have ht : a*q*Z / ((1+b*q)*Y) * Y = X-Y := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hYZ).2
    linear_combination -Y * h1
  rw [ht]
  ring
