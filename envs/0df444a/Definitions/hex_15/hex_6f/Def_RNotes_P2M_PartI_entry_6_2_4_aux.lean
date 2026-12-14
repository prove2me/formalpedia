-- Prove2me | Definitions.hex_15.hex_6f.Def_RNotes_P2M_PartI_entry_6_2_4_aux
-- name    : RNotes_P2M_PartI_entry_6_2_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:31:35.468358+00:00
-- url     : https://prove2.me/theorems/156f25b9-679f-58c7-8fa3-4dd14a3ada3a
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_2_4_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_2_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_2_4_aux of the rnote repository at d8d674d3.

import Definitions.hex_02.hex_a9.Def_RamanujanLostNotebook_PartI_ch06_ch6Coeff
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open scoped BigOperators Topology

noncomputable section

private theorem e624_bridge (x q : ℂ) (n : ℕ) :
    qPoch x q n = Upstream.finiteQPoch x q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range x q n).symm

private theorem e624_reciprocal (q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / qPoch q q n) (1 / qPochInf z q) := by
  have h := (qBinomialSeries_summable 0 q z hq hz).hasSum
  change HasSum (qBinomialTerm 0 q z) (qBinomialSeries 0 q z) at h
  rw [qBinomialTheorem 0 q z hq hz, zero_mul] at h
  have hp : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hp] at h
  have hfun : qBinomialTerm 0 q z =
      (fun n : ℕ => z ^ n / Upstream.finiteQPoch q q n) := by
    funext n
    have hz0 : Upstream.finiteQPoch (0 : ℂ) q n = 1 := by
      rw [RNotes.finiteQPoch_eq_prod_range]
      simp
    rw [qBinomialTerm, qBinomialCoefficient, hz0]
    ring
  rw [hfun] at h
  simpa [e624_bridge, qPochInf, qPochhammerInfinity, qPochhammerFactor] using h

private theorem e624_reciprocal_norm_summable (q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖z ^ n / qPoch q q n‖) := by
  have h := qBinomialSeries_norm_summable 0 q z hq hz
  convert h using 1
  ext n
  have hz0 : Upstream.finiteQPoch (0 : ℂ) q n = 1 := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    simp
  rw [qBinomialTerm, qBinomialCoefficient, hz0, e624_bridge]
  ring_nf

theorem e624_part1 (a b q : ℂ) (hq : ‖q‖ < 1) (x : ℂ)
    (hax : ‖a * x‖ < 1) (hbx : ‖b * x‖ < 1) :
    HasSum (fun n : ℕ => ch6Coeff a b q n * x ^ n)
      (1 / (qPochInf (a * x) q * qPochInf (b * x) q)) := by
  have hf : Summable (fun k => ‖(b*x)^k / qPoch q q k‖) :=
    e624_reciprocal_norm_summable q (b*x) hq hbx
  have hg : Summable (fun k => ‖(a*x)^k / qPoch q q k‖) :=
    e624_reciprocal_norm_summable q (a*x) hq hax
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf hg
  have hsummand : ∀ n, (∑ k ∈ Finset.range (n+1),
      (b*x)^k / qPoch q q k * ((a*x)^(n-k) / qPoch q q (n-k))) = ch6Coeff a b q n * x^n := by
    intro n
    rw [ch6Coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa using Finset.mem_range.1 hk
    calc (b*x)^k / qPoch q q k * ((a*x)^(n-k) / qPoch q q (n-k))
        = (b^k * x^k) * (a^(n-k) * x^(n-k)) / (qPoch q q k * qPoch q q (n-k)) := by
          rw [mul_pow, mul_pow, div_mul_div_comm]
      _ = (a^(n-k) * b^k) * (x^k * x^(n-k)) / (qPoch q q k * qPoch q q (n-k)) := by ring
      _ = (a^(n-k) * b^k) * x^n / (qPoch q q k * qPoch q q (n-k)) := by
          rw [← pow_add, Nat.add_sub_of_le hk']
      _ = a^(n-k) * b^k / (qPoch q q (n-k) * qPoch q q k) * x^n := by ring
  have hfval : (∑' k, (b*x)^k / qPoch q q k) = 1 / qPochInf (b*x) q :=
    (e624_reciprocal q (b*x) hq hbx).tsum_eq
  have hgval : (∑' k, (a*x)^k / qPoch q q k) = 1 / qPochInf (a*x) q :=
    (e624_reciprocal q (a*x) hq hax).tsum_eq
  have hcauchy' : HasSum (fun n => ch6Coeff a b q n * x^n)
      ((∑' k, (b*x)^k / qPoch q q k) * (∑' k, (a*x)^k / qPoch q q k)) :=
    hcauchy.congr_fun (fun n => (hsummand n).symm)
  rw [hfval, hgval] at hcauchy'
  convert hcauchy' using 1
  ring

private noncomputable def e624_K (a b q : ℂ) (n m : ℕ) : ℂ :=
  eTerm q (-a) n * eTerm q (-b) m * q^(n*m)

private theorem e624_K_eq (a b q : ℂ) (n m : ℕ) :
    e624_K a b q n m = a^n * b^m * q^(RNotesQseries.triangular (n+m)) /
      (qPoch q q n * qPoch q q m) := by
  have hneg (x : ℂ) (k : ℕ) : (-1:ℂ)^k * (-x)^k = x^k := by
    rw [show (-x)^k = (-1:ℂ)^k * x^k by rw [← mul_pow, neg_one_mul]]
    rw [show (-1:ℂ)^k * ((-1:ℂ)^k * x^k) = ((-1:ℂ)^k * (-1:ℂ)^k) * x^k by ring]
    rw [show (-1:ℂ)^k * (-1:ℂ)^k = 1 by
      rw [← pow_add, show k + k = 2 * k by ring, pow_mul]; simp]
    rw [one_mul]
  unfold e624_K eTerm
  rw [e624_bridge, e624_bridge]
  have h1 : (-1:ℂ)^n * q^(n*(n+1)/2) * (-a)^n = q^(n*(n+1)/2) * a^n := by
    rw [show (-1:ℂ)^n * q^(n*(n+1)/2) * (-a)^n
        = q^(n*(n+1)/2) * ((-1:ℂ)^n * (-a)^n) by ring]
    rw [hneg]
  have h2 : (-1:ℂ)^m * q^(m*(m+1)/2) * (-b)^m = q^(m*(m+1)/2) * b^m := by
    rw [show (-1:ℂ)^m * q^(m*(m+1)/2) * (-b)^m
        = q^(m*(m+1)/2) * ((-1:ℂ)^m * (-b)^m) by ring]
    rw [hneg]
  rw [h1, h2]
  rw [RNotes.PartII.Chapter01.Entry_1_7_1.triangular_add]
  simp only [RNotesQseries.triangular]
  rw [pow_add, pow_add]
  ring

private theorem e624_K_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => e624_K a b q p.1 p.2) := by
  have ha := summable_eTerm q (-a) hq
  have hb := summable_eTerm q (-b) hq
  apply (ha.norm.mul_of_nonneg hb.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
  rintro ⟨n,m⟩
  rw [e624_K, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (norm_nonneg q) hq.le : ‖q‖^(n*m) ≤ 1)
    (mul_nonneg (norm_nonneg (eTerm q (-a) n)) (norm_nonneg (eTerm q (-b) m)))

private theorem e624_fiber (a b q : ℂ) (n : ℕ) :
    (∑' p : (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({n} : Set ℕ),
      e624_K a b q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) =
      ch6Coeff a b q n * q^(RNotesQseries.triangular n) := by
  rw [tsum_subtype ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({n} : Set ℕ))
    (fun p : ℕ × ℕ => e624_K a b q p.1 p.2)]
  rw [tsum_eq_sum (s := (Finset.range (n+1)).image (fun k => (n-k, k)))]
  · rw [Finset.sum_image]
    · rw [ch6Coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hk' : k ≤ n := by omega
      rw [Set.indicator_of_mem (by simp only [Set.mem_singleton_iff, Set.mem_preimage]; omega)]
      rw [e624_K_eq]
      rw [show n - k + k = n by omega]
      ring
    · intro p hp p' hp' hpp
      simp only [Prod.mk.injEq] at hpp
      exact hpp.2
  · intro p hp
    by_cases hpn : p.1 + p.2 = n
    · exfalso
      apply hp
      apply Finset.mem_image.mpr
      refine ⟨p.2, ?_, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Prod.ext (by omega) (by omega)
    · rw [Set.indicator, if_neg]
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact hpn

private theorem e624_ne (b q : ℂ)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-b*q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  change 1-(-b*q)*q^k ≠ 0
  rw [show 1-(-b*q)*q^k=1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem e624_term (a b q : ℂ) (n : ℕ) :
    ch6Term a b 0 q n = eTerm q (-a) n / Upstream.finiteQPoch (-b*q) q n := by
  simp only [ch6Term, zero_mul, add_zero, Finset.prod_const, Finset.card_range,
    e624_bridge, eTerm]
  rw [show (-a)^n = (-1 : ℂ)^n * a^n by
    rw [← mul_pow, neg_one_mul]]
  have hsign : (-1 : ℂ) ^ (n * 2) = 1 := by
    rw [Nat.mul_comm n 2, pow_mul]
    norm_num
  ring_nf
  rw [hsign, mul_one]

private theorem e624_row (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) (n : ℕ) :
    (∑' m : ℕ, e624_K a b q n m) =
      qPochhammerInfinity (-b*q) q * ch6Term a b 0 q n := by
  calc
    (∑' m : ℕ, e624_K a b q n m) =
        eTerm q (-a) n * eSeries q (-b*q^n) := by
      unfold eSeries
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      unfold e624_K eTerm
      rw [mul_pow, pow_mul]
      ring
    _ = _ := by
      rw [eSeries_eq q (-b*q^n) hq, e624_term]
      rw [show (-b*q^n)*q=(-b*q)*q^n by ring]
      rw [qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq n]
      have hne : Upstream.finiteQPoch (-(b*q)) q n ≠ 0 := by
        simpa only [neg_mul] using e624_ne b q hb n
      field_simp [hne]

theorem e624_part2 (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q^(k+1) ≠ 0) :
    HasSum (fun n : ℕ => ch6Coeff a b q n * q^(n * (n + 1) / 2))
      (ch6P a b 0 q) := by
  have hK := e624_K_summable a b q hq
  have hfiber := hK.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + p.2)
  have hfiber' : HasSum (fun n => ch6Coeff a b q n * q^(n*(n+1)/2))
      (∑' p : ℕ × ℕ, e624_K a b q p.1 p.2) :=
    hfiber.congr_fun (fun n => (e624_fiber a b q n).symm)
  have hrow : HasSum (fun n => qPochhammerInfinity (-b*q) q * ch6Term a b 0 q n)
      (∑' p : ℕ × ℕ, e624_K a b q p.1 p.2) :=
    (hK.hasSum.prod_fiberwise (fun n => (hK.prod_factor n).hasSum)).congr_fun
      (fun n => (e624_row a b q hq hb n).symm)
  have hval : (∑' p : ℕ × ℕ, e624_K a b q p.1 p.2) = ch6P a b 0 q := by
    rw [← hrow.tsum_eq]
    rw [ch6P, ch6G, ← tsum_mul_left]
    simp [qPochInf, qPochhammerInfinity, qPochhammerFactor]
  rw [hval] at hfiber'
  exact hfiber'

end
end RamanujanLostNotebook.PartI


