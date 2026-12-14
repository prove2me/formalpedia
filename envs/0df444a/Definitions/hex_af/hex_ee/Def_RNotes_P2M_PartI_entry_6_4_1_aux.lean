-- Prove2me | Definitions.hex_af.hex_ee.Def_RNotes_P2M_PartI_entry_6_4_1_aux
-- name    : RNotes_P2M_PartI_entry_6_4_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:12:36.732816+00:00
-- url     : https://prove2.me/theorems/afee1706-5fd7-5728-8815-9dedde936767
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_4_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_4_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_4_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ff.hex_02.Def_RNotes_P2M_PartI_theorem_6_4_1_aux
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

private theorem e641_qPoch_eq (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

/-- The tail limit for entry 6.4.1: `P(a q^n, b q^(n-1), l q^n) → 1`. -/
theorem e641_tail_limit (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Tendsto (fun n : ℕ => ch6P (a * q^n) (b * q^(n-1)) (l * q^n) q) atTop (𝓝 1) := by
  let W : ℕ → ℂ := fun n => qPochhammerInfinity (-b * q^n) q
  let Gterm : ℕ → ℕ → ℂ := fun n k =>
    (∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j)) *
      (q^(k*(k+1)/2) / qPoch q q k) / qPoch (-b * q^n) q k
  let G : ℕ → ℂ := fun n => ∑' k : ℕ, Gterm n k
  have hW : Tendsto W atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-b) q hq
  have hterm_lim : ∀ k : ℕ, Tendsto (fun n : ℕ => Gterm n k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
    intro k
    by_cases hk : k = 0
    · subst k
      have heq : (fun n : ℕ => Gterm n 0) = fun _ => 1 := by
        funext n
        simp [Gterm, qPoch]
      rw [heq]
      simpa using tendsto_const_nhds (x := (1:ℂ))
    · have hq1 : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      have hP : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j))
          atTop (𝓝 0) := by
        have h : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j))
            atTop (𝓝 (∏ _j ∈ Finset.range k, (0:ℂ))) := by
          refine tendsto_finsetProd (f := fun j (n : ℕ) => a * q^n + l * q^n * q^j)
            (a := fun _ => 0) (Finset.range k) (fun j _ => ?_)
          have h1 : Tendsto (fun n : ℕ => a * q^n) atTop (𝓝 0) := by
            simpa using hq1.const_mul a
          have h2 : Tendsto (fun n : ℕ => l * q^n * q^j) atTop (𝓝 0) := by
            simpa using (hq1.const_mul l).mul_const (q^j)
          have hsum := h1.add h2
          simpa using hsum
        simpa [Finset.prod_const, Finset.card_range, hk] using h
      have hD : Tendsto (fun n : ℕ => qPoch (-b * q^n) q k) atTop (𝓝 1) := by
        have h := tendsto_finiteQPoch_parameter_qpow (-b) q hq k
        have hqPoch : (fun n : ℕ => qPoch (-b * q^n) q k) =
            (fun n : ℕ => Upstream.finiteQPoch (-b * q^n) q k) := by
          funext n
          exact e641_qPoch_eq (-b * q^n) q k
        rw [hqPoch]
        simpa using h
      have hconst : Tendsto (fun _ : ℕ => q^(k*(k+1)/2) / qPoch q q k) atTop
          (𝓝 (q^(k*(k+1)/2) / qPoch q q k)) := tendsto_const_nhds
      have hmain := (hP.mul hconst).div hD (by norm_num : (1:ℂ) ≠ 0)
      have hlimval : (0 * (q^(k*(k+1)/2) / qPoch q q k)) / 1 = 0 := by simp
      rw [hlimval] at hmain
      rw [if_neg hk]
      refine Tendsto.congr (fun n => ?_) hmain
      rfl
  obtain ⟨C1, hC10, hC1⟩ := ch641_W_upper b q hq
  obtain ⟨C2, hC20, hC2⟩ := ch641_W_lower b q hq hb
  obtain ⟨C3, hC30, hC3⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound q hq
  have hC1pos : 0 < C1 := lt_of_lt_of_le hC20 ((hC2 0).trans (hC1 0))
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖Gterm n k‖ ≤
      ((C1/C2) * C3) * ((‖a‖+‖l‖)^k * ‖q‖^(k*(k+1)/2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    intro k
    have hPbound : ‖∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j)‖ ≤ (‖a‖+‖l‖)^k := by
      rw [norm_prod]
      calc
        ∏ j ∈ Finset.range k, ‖a * q^n + l * q^n * q^j‖
            ≤ ∏ j ∈ Finset.range k, (‖a‖+‖l‖) := by
              apply Finset.prod_le_prod
              · intro j hj; positivity
              · intro j hj
                calc
                  ‖a * q^n + l * q^n * q^j‖ ≤ ‖a * q^n‖ + ‖l * q^n * q^j‖ := norm_add_le _ _
                  _ ≤ ‖a‖ + ‖l‖ := by
                    have hqle1 : ‖q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
                    have hqlej : ‖q‖^j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
                    have hnorm1 : ‖a * q^n‖ = ‖a‖ * ‖q‖^n := by rw [norm_mul, norm_pow]
                    have hnorm2 : ‖l * q^n * q^j‖ = ‖l‖ * ‖q‖^n * ‖q‖^j := by
                      rw [norm_mul, norm_mul, norm_pow, norm_pow]
                    rw [hnorm1, hnorm2]
                    have hX : ‖l‖ * ‖q‖^n * ‖q‖^j ≤ ‖l‖ := by
                      have h1 : ‖q‖^n * ‖q‖^j ≤ 1 :=
                        mul_le_one₀ hqle1 (pow_nonneg (norm_nonneg q) _) hqlej
                      calc ‖l‖ * ‖q‖^n * ‖q‖^j = ‖l‖ * (‖q‖^n * ‖q‖^j) := by ring
                        _ ≤ ‖l‖ := mul_le_of_le_one_right (norm_nonneg l) h1
                    have ha : ‖a‖ * ‖q‖^n ≤ ‖a‖ :=
                      mul_le_of_le_one_right (norm_nonneg a) hqle1
                    linarith
                  _ = _ := rfl
        _ = (‖a‖+‖l‖)^k := by rw [Finset.prod_const, Finset.card_range]
    have hqPoch_inv : ‖qPoch q q k‖⁻¹ ≤ C3 := by
      rw [← norm_inv, e641_qPoch_eq]
      exact hC3 k
    have hD_lower : C2/C1 ≤ ‖qPoch (-b * q^n) q k‖ := by
      rw [e641_qPoch_eq]
      have harg : -b * q^n = (-b*q)*q^(n-1) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [harg]
      have harg2 : (-b*q)*q^(n-1)*q^k = (-b*q)*q^(n-1+k) := by
        rw [pow_add]; ring
      have hpos2 : 0 < ‖qPochhammerInfinity ((-b*q)*q^(n-1+k)) q‖ :=
        lt_of_lt_of_le hC20 (hC2 (n-1+k))
      have htail : qPochhammerInfinity ((-b*q)*q^(n-1)*q^k) q ≠ 0 := by
        rw [harg2]; exact norm_pos_iff.mp hpos2
      have hdiv := qPochhammerInfinity_div_shift ((-b*q)*q^(n-1)) q hq k htail
      rw [harg2] at hdiv
      rw [← hdiv, norm_div, div_le_div_iff₀ hC1pos hpos2]
      calc C2 * ‖qPochhammerInfinity ((-b*q)*q^(n-1+k)) q‖ ≤ C2 * C1 :=
            mul_le_mul_of_nonneg_left (hC1 (n-1+k)) hC20.le
        _ ≤ ‖qPochhammerInfinity ((-b*q)*q^(n-1)) q‖ * C1 :=
            mul_le_mul_of_nonneg_right (hC2 (n-1)) hC1pos.le
    have hDpos : 0 < ‖qPoch (-b * q^n) q k‖ := by
      have h := hD_lower
      have : 0 < C2/C1 := div_pos hC20 hC1pos
      linarith
    have hD_inv : 1 / ‖qPoch (-b * q^n) q k‖ ≤ C1/C2 := by
      rw [div_le_div_iff₀ hDpos hC20, one_mul, mul_comm C1]
      have h := hD_lower
      rwa [div_le_iff₀ hC1pos] at h
    unfold Gterm
    rw [norm_div, norm_mul, norm_div, norm_pow]
    have h2 : ‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖ ≤ ‖q‖^(k*(k+1)/2) * C3 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hqPoch_inv (pow_nonneg (norm_nonneg q) _)
    calc
      ‖∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j)‖ *
          (‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖) / ‖qPoch (-b * q^n) q k‖
          = (‖∏ j ∈ Finset.range k, (a * q^n + l * q^n * q^j)‖ *
              (‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖)) *
              (1 / ‖qPoch (-b * q^n) q k‖) := by ring
      _ ≤ ((‖a‖+‖l‖)^k * (‖q‖^(k*(k+1)/2) * C3)) * (C1/C2) := by
        apply mul_le_mul
        · exact mul_le_mul hPbound h2 (by positivity) (by positivity)
        · exact hD_inv
        · positivity
        · positivity
      _ = ((C1/C2) * C3) * ((‖a‖+‖l‖)^k * ‖q‖^(k*(k+1)/2)) := by ring
  have hG : Tendsto G atTop (𝓝 1) := by
    have hsum : Summable (fun k : ℕ => ((C1/C2) * C3) *
        ((‖a‖+‖l‖)^k * ‖q‖^(k*(k+1)/2))) := by
      have htri := RNotes.PartII.Chapter07.EulerExpansion.summable_tri (‖a‖+‖l‖) q (by positivity) hq
      exact htri.mul_left _
    have hlim := tendsto_tsum_of_dominated_convergence hsum hterm_lim hbound
    have hg : (∑' k : ℕ, (if k = 0 then (1:ℂ) else 0)) = 1 := by
      simpa using hasSum_ite_eq (0:ℕ) (1:ℂ)
    rw [hg] at hlim
    exact hlim
  have hmain : Tendsto (fun n => W n * G n) atTop (𝓝 1) := by
    have h := hW.mul hG
    rwa [mul_one] at h
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have harg : -(b * q^m) * q = -b * q^(m+1) := by ring
  show qPochhammerInfinity (-b * q^(m+1)) q *
      ∑' k : ℕ, (∏ j ∈ Finset.range k, (a * q^(m+1) + l * q^(m+1) * q^j)) *
        (q^(k*(k+1)/2) / qPoch q q k) / qPoch (-b * q^(m+1)) q k =
    qPochhammerInfinity (-(b * q^(m+1-1)) * q) q *
      ∑' k : ℕ, (∏ j ∈ Finset.range k, (a * q^(m+1) + l * q^(m+1) * q^j)) *
        q^(k*(k+1)/2) / (qPoch q q k * qPoch (-(b * q^(m+1-1)) * q) q k)
  rw [Nat.add_sub_cancel, harg]
  congr 1
  exact tsum_congr fun k => by rw [mul_div_assoc', div_div]

end
end RamanujanLostNotebook.PartI


