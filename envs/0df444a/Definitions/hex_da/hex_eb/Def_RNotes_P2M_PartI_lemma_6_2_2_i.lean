-- Prove2me | Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
-- name    : RNotes_P2M_PartI_lemma_6_2_2_i
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:49:16.692192+00:00
-- url     : https://prove2.me/theorems/daeba3b6-6574-5589-ad6e-a0cea7aee3b5
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_6_2_2_i
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_6_2_2_i` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_6_2_2_i of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_6_2_2_i`

Title: q-difference relation i.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.2.2, p. 145, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open Filter
open scoped Topology BigOperators

private theorem m622_tri (n : ℕ) :
    (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  omega

private theorem m622_step (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = qPoch x q n * (1-x*q^n) := by
  simp only [qPoch, Finset.prod_range_succ]

private theorem m622_front (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = (1-x)*qPoch (x*q) q n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [m622_step x q (n+1), ih, m622_step (x*q) q n, pow_succ]
    ring

private theorem m622_ne (x q : ℂ)
    (h : ∀ k : ℕ, 1-x*q^k ≠ 0) (n : ℕ) : qPoch x q n ≠ 0 := by
  unfold qPoch
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => h k)

private theorem m622_qne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch q q n ≠ 0 := by
  apply m622_ne
  intro k
  apply sub_ne_zero.mpr
  intro h
  have hh : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [pow_succ', ← h, norm_one] at hh
  exact (lt_irrefl 1) hh

private theorem m622_bne (b q : ℂ)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    qPoch (-b*q) q n ≠ 0 := by
  apply m622_ne
  intro k
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem m622_sum (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    Summable (ch6Term a b l q) := by
  let g : ℕ → ℂ := fun n => (a+l*q^n)*q^(n+1)/((1-q^(n+1))*(1+b*q^(n+1)))
  have hrec (n : ℕ) : ch6Term a b l q (n+1) = ch6Term a b l q n * g n := by
    have hqf : 1-q^(n+1) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have hh : ‖q^(n+1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [← he, norm_one] at hh
      exact (lt_irrefl 1) hh
    simp only [ch6Term]
    rw [Finset.prod_range_succ, m622_tri, pow_add,
      m622_step q q n, m622_step (-b*q) q n]
    unfold g
    rw [show q*q^n=q^(n+1) by rw [pow_succ'],
      show 1-(-b*q)*q^n=1+b*q^(n+1) by rw [pow_succ]; ring]
    field_simp [m622_qne q hq n, m622_bne b q hb n, hqf, hb n] <;> ring
  have hp : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hg : Tendsto g atTop (𝓝 0) := by
    have hp0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have hOne : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht : Tendsto g atTop (𝓝 ((a+l*0)*0/((1-0)*(1+b*0)))) := by
      unfold g
      exact ((ha.add (hp0.const_mul l)).mul hp).div
        ((hOne.sub hp).mul
          (hOne.add (hp.const_mul b)))
        (show (1-0:ℂ)*(1+b*0) ≠ 0 by simp)
    rw [show (a+l*0)*0/((1-0)*(1+b*0)) = (0 : ℂ) by simp] at ht
    exact ht
  have hev : ∀ᶠ n in atTop, ‖g n‖ ≤ 1/2 := by
    have ht := hg.norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  rw [hrec, norm_mul]
  calc
    _ ≤ ‖ch6Term a b l q n‖ * (1/2) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

private theorem m622_prodfront (a l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range (n+1), (a+l*q^k)) =
      (a+l)*(∏ k ∈ Finset.range n, (a+l*q^(k+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
    ring

private theorem m622_scale (a l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (a*q+l*q*q^k)) =
      (∏ k ∈ Finset.range n, (a+l*q^k))*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
    ring

private theorem m622_scale2 (a l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (a*q+l*q^2*q^k)) =
      (∏ k ∈ Finset.range n, (a+l*q^(k+1)))*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ q n]
    ring

theorem lemma_6_2_2_i (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P a b l q = ch6P (a * q) b (l * q) q + (a * q + l * q) * ch6P (a * q) (b * q) (l * q ^ 2) q := by
  have hb' (k : ℕ) : 1+(b*q)*q^(k+1) ≠ 0 := by
    rw [show (b*q)*q^(k+1)=b*q^(k+1+1) by rw [pow_succ']; ring]
    exact hb (k+1)
  have hs := m622_sum a b l q hq hb
  have ht := m622_sum (a*q) b (l*q) q hq hb
  refine ⟨hs, ?_⟩
  have hr : (1+b*q)*(ch6G a b l q-ch6G (a*q) b (l*q) q) =
      (a*q+l*q)*ch6G (a*q) (b*q) (l*q^2) q := by
    unfold ch6G
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : ch6Term a b l q 0-ch6Term (a*q) b (l*q) q 0=0 := by
      simp [ch6Term,qPoch]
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
    have hb0 : 1+b*q ≠ 0 := by simpa using hb 0
    simp only [ch6Term, m622_scale, m622_scale2, m622_tri, pow_add]
    rw [m622_step q q n, m622_front (-b*q) q n]
    rw [show 1-(-b*q)=1+b*q by ring,
      show (-b*q)*q=(-(b*q))*q by ring,
      show q*q^n=q^(n+1) by rw [pow_succ']]
    rw [m622_prodfront]
    have hX := m622_qne q hq n
    have hZ := m622_bne (b*q) q hb' n
    field_simp [hX,hZ,hb0,hqf] <;> (try rw [pow_succ q n]) <;> ring
  have hp := qPochhammerInfinity_one_step (-b*q) q hq
  rw [show 1-(-b*q)=1+b*q by ring,
    show (-b*q)*q=(-(b*q))*q by ring] at hp
  unfold ch6P
  change qPochhammerInfinity (-b*q) q * ch6G a b l q =
    qPochhammerInfinity (-b*q) q * ch6G (a*q) b (l*q) q +
      (a*q+l*q)*(qPochhammerInfinity (-(b*q)*q) q *
        ch6G (a*q) (b*q) (l*q^2) q)
  rw [hp]
  linear_combination qPochhammerInfinity (-(b*q)*q) q * hr
end RamanujanLostNotebook.PartI


