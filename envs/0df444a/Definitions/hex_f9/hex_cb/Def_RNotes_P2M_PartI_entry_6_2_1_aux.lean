-- Prove2me | Definitions.hex_f9.hex_cb.Def_RNotes_P2M_PartI_entry_6_2_1_aux
-- name    : RNotes_P2M_PartI_entry_6_2_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:52:18.274579+00:00
-- url     : https://prove2.me/theorems/f9cb64cb-e078-535d-93f3-9f6cdc0eae4e
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_2_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_2_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_2_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for `entry_6_2_1`

General-`a` tail limit: `ch6Tail a b l q n -> 1` as `n -> ∞`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology

noncomputable section

/-- The exponent of `q` in the `a`-parameter of `ch6Tail`. -/
def e621M (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (n+1)/2

/-- The shifted analytic product factor in the tail limit. -/
noncomputable def e621W (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

theorem e621W_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e621W b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

theorem e621W_ne (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (m : ℕ) :
    e621W b q m ≠ 0 := by
  unfold e621W
  refine qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hq ?_
  intro k
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  have hpow : (1:ℂ) - (-b*q*q^m)*q^j = 1 + b*q^(m+j+1) := by ring
  rw [hpow]
  exact hb (m+j)

theorem e621W_upper_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖e621W b q m‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (e621W b q) (e621W_lim b q hq)).exists_norm_le
  exact ⟨C, (norm_nonneg _).trans (hC _ ⟨0, rfl⟩), fun m => hC _ ⟨m, rfl⟩⟩

theorem e621W_lower_bound (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, C ≤ ‖e621W b q m‖ := by
  have hinv : Tendsto (fun m : ℕ => (e621W b q m)⁻¹) atTop (𝓝 1) := by
    simpa using (e621W_lim b q hq).inv₀ (one_ne_zero : (1:ℂ) ≠ 0)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto
    (fun m : ℕ => (e621W b q m)⁻¹) hinv).exists_norm_le
  have hC0 : 0 < C := by
    have h := hC _ ⟨0, rfl⟩
    have hne : (e621W b q 0)⁻¹ ≠ 0 := inv_ne_zero (e621W_ne b q hq hb 0)
    have : 0 < ‖(e621W b q 0)⁻¹‖ := norm_pos_iff.mpr hne
    linarith
  refine ⟨1/C, one_div_pos.mpr hC0, fun m => ?_⟩
  have hne : e621W b q m ≠ 0 := e621W_ne b q hq hb m
  have hpos : 0 < ‖e621W b q m‖ := norm_pos_iff.mpr hne
  have h := hC _ ⟨m, rfl⟩
  rw [norm_inv] at h
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  rw [div_le_iff₀ hC0]
  rwa [mul_comm]

theorem e621_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

theorem e621_qPochInf (a q : ℂ) :
    qPochInf a q = qPochhammerInfinity a q := rfl

theorem e621_qPoch_eq (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (m k : ℕ) :
    qPoch (-b*q^(m+1)) q k = e621W b q m / e621W b q (m+k) := by
  have hfac := qPochhammerInfinity_eq_finite_mul_shift (-b*q^(m+1)) q hq k
  have hW1 : e621W b q m = qPochInf (-b*q^(m+1)) q := by
    unfold e621W
    congr 1
    rw [pow_succ']; ring
  have hW2 : e621W b q (m+k) = qPochInf ((-b*q^(m+1))*q^k) q := by
    unfold e621W
    congr 1
    rw [pow_add]; ring
  rw [hW1, hW2]
  rw [eq_div_iff (by
    rw [← hW2]
    exact e621W_ne b q hq hb (m+k))]
  rw [e621_qPoch, e621_qPochInf, e621_qPochInf]
  exact hfac.symm

theorem e621W_eq (b q : ℂ) (n : ℕ) :
    qPochInf (-(b*q^(n/2))*q) q = e621W b q (n/2) := by
  unfold e621W qPochInf qPochhammerInfinity qPochhammerFactor
  congr 1
  funext k
  ring

/-- The `k`-th term of the tail series. -/
noncomputable def e621Term (a b l q : ℂ) (n k : ℕ) : ℂ :=
  ch6Term (a * q ^ (e621M n)) (b * q ^ (n/2)) (l * q ^ n) q k

/-- The polynomial product in the tail term tends to zero for `k ≥ 1`. -/
theorem e621_prod_lim (a l q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (a * q ^ (e621M n) + l * q^n * q^j)) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.prod_range_succ]
    have hqM : Tendsto (fun n : ℕ => q^(e621M n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hqhalf : Tendsto (fun n : ℕ => q^(n/2)) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
        have hidx : Tendsto (fun n : ℕ => n/2) atTop atTop :=
          tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩)
        exact h.comp hidx
      have hnormhalf : Tendsto (fun n : ℕ => ‖q^(n/2)‖) atTop (𝓝 0) := by
        simpa using hqhalf.norm
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnormhalf
      · intro n; simp
      · intro n
        show ‖q ^ e621M n‖ ≤ ‖q ^ (n / 2)‖
        rw [norm_pow, norm_pow]
        apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
        unfold e621M
        split_ifs <;> omega
    have ha : Tendsto (fun n : ℕ => a * q^(e621M n)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hqM
    have hqk : Tendsto (fun n : ℕ => l * q^n * q^k) atTop (𝓝 0) := by
      have hqn : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      have h1 : Tendsto (fun n : ℕ => l * q^n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hqn
      have h2 : Tendsto (fun n : ℕ => (l * q^n) * q^k) atTop (𝓝 (0 * q^k)) :=
        h1.mul tendsto_const_nhds
      simpa [mul_assoc] using h2
    have hsum : Tendsto (fun n : ℕ => a * q^(e621M n) + l * q^n * q^k) atTop (𝓝 0) := by
      simpa using ha.add hqk
    have h := ih.mul hsum
    simpa [if_neg (Nat.succ_ne_zero k)] using h

theorem e621Term_lim (a b l q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => e621Term a b l q n k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  have hprod := e621_prod_lim a l q hq k
  have hqPoch : Tendsto (fun n : ℕ => qPoch (-b*q^(n/2+1)) q k) atTop (𝓝 1) := by
    have h := tendsto_finiteQPoch_parameter_qpow (-b*q) q hq k
    have hidx : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩)
    have hcomp := h.comp hidx
    refine hcomp.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [e621_qPoch]
    rw [show (-b*q)*q^(n/2) = -b*q^(n/2+1) by rw [pow_succ']; ring]
  have hqpow : Tendsto (fun n : ℕ => q^(k*(k+1)/2)) atTop
      (𝓝 (q^(k*(k+1)/2))) := tendsto_const_nhds
  have hden : Tendsto (fun n : ℕ => qPoch q q k * qPoch (-b*q^(n/2+1)) q k) atTop
      (𝓝 (qPoch q q k * 1)) := tendsto_const_nhds.mul hqPoch
  have hqq : qPoch q q k ≠ 0 := by
    unfold qPoch
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [sub_ne_zero]
    intro h
    have h1 : ‖q * q ^ j‖ < 1 := by
      rw [← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
    rw [← h, norm_one] at h1
    exact lt_irrefl _ h1
  have hdiv : Tendsto (fun n : ℕ => q^(k*(k+1)/2) / (qPoch q q k * qPoch (-b*q^(n/2+1)) q k)) atTop
      (𝓝 (q^(k*(k+1)/2) / (qPoch q q k * 1))) := by
    have hne : qPoch q q k * 1 ≠ 0 := by rw [mul_one]; exact hqq
    refine (hqpow.div hden hne).congr' ?_
    filter_upwards with n
    rfl
  have h := hprod.mul hdiv
  have heq : (fun n : ℕ => e621Term a b l q n k) =
      (fun n : ℕ => (∏ j ∈ Finset.range k, (a * q ^ (e621M n) + l * q^n * q^j)) *
        (q^(k*(k+1)/2) / (qPoch q q k * qPoch (-b*q^(n/2+1)) q k))) := by
    funext n
    unfold e621Term ch6Term
    rw [show -(b*q^(n/2))*q = -b*q^(n/2+1) by rw [pow_succ']; ring]
    ring
  rw [heq]
  have hlim : (if k = 0 then 1 else 0) * (q^(k*(k+1)/2) / (qPoch q q k * 1)) =
      (if k = 0 then 1 else 0) := by
    by_cases hk : k = 0
    · subst k
      simp [qPoch]
    · simp [hk]
  rw [hlim] at h
  exact h

theorem e621Term_bound (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k,
      ‖e621Term a b l q n k‖ ≤ C * ‖ch6Term ((‖a‖+‖l‖ : ℝ) : ℂ) 0 0 q k‖ := by
  obtain ⟨C1, hC10, hC1⟩ := e621W_upper_bound b q hq
  obtain ⟨C2, hC20, hC2⟩ := e621W_lower_bound b q hq hb
  have hA0 : 0 ≤ ‖a‖ + ‖l‖ := by positivity
  refine ⟨C1/C2, div_nonneg hC10 hC20.le, fun n k => ?_⟩
  have hfact : e621Term a b l q n k =
      (∏ j ∈ Finset.range k, (a * q ^ (e621M n) + l * q^n * q^j)) *
        (q^(k*(k+1)/2) / qPoch q q k) * (qPoch (-b*q^(n/2+1)) q k)⁻¹ := by
    unfold e621Term ch6Term
    rw [show -(b*q^(n/2))*q = -b*q^(n/2+1) by rw [pow_succ']; ring]
    ring
  have hCt : ch6Term ((‖a‖+‖l‖ : ℝ) : ℂ) 0 0 q k =
      (((‖a‖+‖l‖ : ℝ) : ℂ))^k * (q^(k*(k+1)/2) / qPoch q q k) := by
    unfold ch6Term
    have h2 : qPoch (-0*q) q k = 1 := by simp [qPoch]
    rw [h2]
    simp only [zero_mul, add_zero, Finset.prod_const, Finset.card_range, mul_one]
    ring
  have hnormC : ‖ch6Term ((‖a‖+‖l‖ : ℝ) : ℂ) 0 0 q k‖ =
      (‖a‖+‖l‖)^k * ‖q^(k*(k+1)/2) / qPoch q q k‖ := by
    rw [hCt, norm_mul, norm_pow, Complex.norm_of_nonneg hA0]
  have hfac : ∀ j : ℕ, ‖a * q ^ (e621M n) + l * q^n * q^j‖ ≤ ‖a‖ + ‖l‖ := by
    intro j
    have h1 : ‖a * q ^ (e621M n)‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h2 : ‖l * q^n * q^j‖ ≤ ‖l‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖l‖ * ‖q‖^n * ‖q‖^j ≤ ‖l‖ * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hq.le
            · exact pow_le_one₀ (norm_nonneg _) hq.le
        _ = ‖l‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hX : ‖∏ j ∈ Finset.range k, (a * q ^ (e621M n) + l * q^n * q^j)‖ ≤
      (‖a‖+‖l‖)^k := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range k, ‖a * q ^ (e621M n) + l * q^n * q^j‖
        ≤ ∏ _j ∈ Finset.range k, (‖a‖+‖l‖) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hfac j)
      _ = (‖a‖+‖l‖)^k := by rw [Finset.prod_const, Finset.card_range]
  have hZ : ‖(qPoch (-b*q^(n/2+1)) q k)⁻¹‖ ≤ C1/C2 := by
    rw [norm_inv, e621_qPoch_eq b q hq hb (n/2) k, norm_div, inv_div]
    exact div_le_div₀ hC10 (hC1 _) hC20 (hC2 _)
  rw [hfact, norm_mul, norm_mul, hnormC]
  calc ‖∏ j ∈ Finset.range k, (a * q ^ (e621M n) + l * q^n * q^j)‖ *
        ‖q^(k*(k+1)/2) / qPoch q q k‖ * ‖(qPoch (-b*q^(n/2+1)) q k)⁻¹‖
      ≤ (‖a‖+‖l‖)^k * ‖q^(k*(k+1)/2) / qPoch q q k‖ * (C1/C2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) hZ
          (norm_nonneg _) (by positivity)
    _ = C1/C2 * ((‖a‖+‖l‖)^k * ‖q^(k*(k+1)/2) / qPoch q q k‖) := by ring

theorem e621_tail_lim (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Tendsto (ch6Tail a b l q) atTop (𝓝 1) := by
  have hW : Tendsto (fun n : ℕ => e621W b q (n/2)) atTop (𝓝 1) := by
    have hidx : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩)
    exact (e621W_lim b q hq).comp hidx
  have hG : Tendsto (fun n : ℕ => ∑' k : ℕ, e621Term a b l q n k) atTop (𝓝 1) := by
    obtain ⟨C, hC0, hC⟩ := e621Term_bound a b l q hq hb
    have hb0 : ∀ k : ℕ, 1 + (0:ℂ) * q^(k+1) ≠ 0 := fun k => by simp
    have hsC : Summable (ch6Term ((‖a‖+‖l‖ : ℝ) : ℂ) 0 0 q) :=
      (lemma_6_2_2_i _ 0 0 q hq hb0).1
    have hs : Summable (fun k => C * ‖ch6Term ((‖a‖+‖l‖ : ℝ) : ℂ) 0 0 q k‖) :=
      (summable_norm_iff.mpr hsC).mul_left C
    have hlim := tendsto_tsum_of_dominated_convergence hs
      (fun k => e621Term_lim a b l q hq k)
      (Filter.Eventually.of_forall fun n k => hC n k)
    have hg : (∑' k : ℕ, (if k = 0 then (1:ℂ) else 0)) = 1 := by
      simpa using (hasSum_ite_eq (0:ℕ) (1:ℂ)).tsum_eq
    rw [hg] at hlim
    exact hlim
  have heq : (fun n : ℕ => ch6Tail a b l q n) =
      (fun n : ℕ => e621W b q (n/2) * ∑' k : ℕ, e621Term a b l q n k) := by
    funext n
    by_cases h : n % 2 = 0
    · simp only [ch6Tail, ch6P, ch6G, e621Term, e621M, h, ↓reduceIte]
      rw [e621W_eq]
    · simp only [ch6Tail, ch6P, ch6G, e621Term, e621M, h, ↓reduceIte]
      rw [e621W_eq]
  simpa only [heq, one_mul] using hW.mul hG

end
end RamanujanLostNotebook.PartI


