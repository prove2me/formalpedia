-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_3_iii
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:26.156928+00:00
-- url     : https://prove2.me/submissions/ee0f454a-47f2-4bec-8021-b4d5897bfb1e

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_f9.hex_cb.Def_RNotes_P2M_PartI_entry_6_2_1_aux
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Definitions.hex_f9.hex_cb.Def_RNotes_P2M_PartI_entry_6_2_1_aux
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_1`

Title: Alternating three-parameter continued fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.1, p. 144, eq. (6.2.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology

noncomputable section

/-- The partial numerators of Entry 6.2.1 are summable in norm. -/
lemma e621_mainNum_summable (a b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖ch6MainNum a b l q (n+1)‖) := by
  set r : ℝ := Real.sqrt ‖q‖ with hrdef
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [hrdef]
    simpa using Real.sqrt_lt_sqrt hq0 hq
  have hgeom : Summable (fun n : ℕ => (‖a‖+‖b‖+‖l‖) * r^n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat (Filter.Eventually.of_forall ?_)
  intro n
  have hqpow : ∀ k : ℕ, ‖q‖^k = r^(2*k) := by
    intro k
    have h : ‖q‖ = r^2 := by rw [hrdef, Real.sq_sqrt hq0]
    rw [h, pow_mul]
  have hqle : ∀ k : ℕ, n ≤ 2*k → ‖q‖^k ≤ r^n := by
    intro k hk
    rw [hqpow k]
    exact pow_le_pow_of_le_one hr0 hr1.le hk
  have hA : ‖q‖^((n+1)/2) ≤ r^n := hqle ((n+1)/2) (by omega)
  have hB : ‖q‖^(n+1) ≤ r^n := hqle (n+1) (by omega)
  have hbound : ‖ch6MainNum a b l q (n+1)‖ ≤ (‖a‖+‖b‖+‖l‖) * r^n := by
    have hqpow_le : ‖q‖^((n+1+1)/2) ≤ ‖q‖^((n+1)/2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hnorm : ‖ch6MainNum a b l q (n+1)‖ ≤
        (‖a‖ + ‖b‖) * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := by
      unfold ch6MainNum
      calc
        ‖(if (n+1) % 2 = 1 then a * q ^ ((n+1+1)/2) else b * q ^ ((n+1)/2)) + l * q^(n+1)‖
            ≤ ‖(if (n+1) % 2 = 1 then a * q ^ ((n+1+1)/2) else b * q ^ ((n+1)/2))‖ +
                ‖l * q^(n+1)‖ := norm_add_le _ _
        _ ≤ (‖a‖ + ‖b‖) * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := by
          apply add_le_add
          · split_ifs
            · rw [norm_mul, norm_pow]
              have h2 : ‖a‖ ≤ ‖a‖ + ‖b‖ := le_add_of_nonneg_right (norm_nonneg b)
              calc
                ‖a‖ * ‖q‖^((n+1+1)/2) ≤ (‖a‖ + ‖b‖) * ‖q‖^((n+1+1)/2) :=
                  mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg q) _)
                _ ≤ (‖a‖ + ‖b‖) * ‖q‖^((n+1)/2) :=
                  mul_le_mul_of_nonneg_left hqpow_le (by positivity)
            · rw [norm_mul, norm_pow]
              have h2 : ‖b‖ ≤ ‖a‖ + ‖b‖ := le_add_of_nonneg_left (norm_nonneg a)
              exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg q) _)
          · rw [norm_mul, norm_pow]
    calc
      ‖ch6MainNum a b l q (n+1)‖ ≤
          (‖a‖ + ‖b‖) * ‖q‖^((n+1)/2) + ‖l‖ * ‖q‖^(n+1) := hnorm
      _ ≤ (‖a‖ + ‖b‖) * r^n + ‖l‖ * r^n := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hA (by positivity)
        · exact mul_le_mul_of_nonneg_left hB (norm_nonneg l)
      _ = (‖a‖+‖b‖+‖l‖) * r^n := by ring
  simpa using hbound

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology
theorem RamanujanLostNotebook.PartI.entry_6_2_1 (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G a b l q ≠ 0) (hreg : ch6RegularCF (ch6MainNum a b l q) (fun _ => 1)) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term (a * q) b (l * q) q) ∧
    ch6HasCF true 1 (ch6MainNum a b l q) (fun _ => 1) (ch6G (a * q) b (l * q) q / ch6G a b l q) := by
  have hsum0 : Summable (ch6Term a b l q) :=
    (lemma_6_2_2_i a b l q hq hb).1
  have hsum1 : Summable (ch6Term (a * q) b (l * q) q) :=
    (lemma_6_2_2_i (a * q) b (l * q) q hq hb).1
  refine ⟨hsum0, hsum1, ?_⟩
  have hrec : ∀ n, ch6Tail a b l q n = ch6Tail a b l q (n+1) +
      ch6MainNum a b l q (n+1) * ch6Tail a b l q (n+2) :=
    ch6Tail_rec a b l q hq hb
  have hsumu : Summable (fun n => ‖ch6MainNum a b l q (n+1)‖) :=
    e621_mainNum_summable a b l q hq
  have hTlim : Tendsto (ch6Tail a b l q) atTop (𝓝 1) :=
    e621_tail_lim a b l q hq hb
  obtain ⟨ha, hd⟩ :=
    ch6_continuant_tendsto_one (ch6MainNum a b l q) (ch6Tail a b l q) hTlim hrec hsumu
  have hT0 : ch6Tail a b l q 0 = qPochInf (-b*q) q * ch6G a b l q := by
    unfold ch6Tail ch6P
    simp
  have hT1 : ch6Tail a b l q 1 = qPochInf (-b*q) q * ch6G (a*q) b (l*q) q := by
    unfold ch6Tail ch6P
    simp
  have hW : qPochInf (-b*q) q ≠ 0 := by
    unfold qPochInf
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : (1:ℂ) - (-b*q)*q^j = 1 + b*q^(j+1) := by ring
    rw [hpow]
    exact hb j
  have hT0ne : ch6Tail a b l q 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hW hG
  have hratio : ch6Tail a b l q 1 / ch6Tail a b l q 0 =
      ch6G (a*q) b (l*q) q / ch6G a b l q := by
    rw [hT0, hT1]
    rw [mul_div_mul_left _ _ hW]
  have hlim := hd.div ha hT0ne
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true, one_mul]
  constructor
  · exact ha.eventually_ne hT0ne
  · exact hlim

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_3_iii`

Title: Two-parameter alternating continued fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.3, p. 148, eq. (iii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G (a * q) b 0 q ≠ 0) (hreg : ch6RegularCF (ch6MainNum a b 0 q) (fun _ => 1)) :
    Summable (ch6Term a b 0 q) ∧
    ch6HasCF false 1 (ch6MainNum a b 0 q) (fun _ => 1)
      (ch6G a b 0 q / ch6G (a * q) b 0 q) := by
  have hsum0 : Summable (ch6Term a b 0 q) :=
    (lemma_6_2_2_i a b 0 q hq hb).1
  refine ⟨hsum0, ?_⟩
  have hrec : ∀ n, ch6Tail a b 0 q n = ch6Tail a b 0 q (n+1) +
      ch6MainNum a b 0 q (n+1) * ch6Tail a b 0 q (n+2) :=
    ch6Tail_rec a b 0 q hq hb
  have hsumu : Summable (fun n => ‖ch6MainNum a b 0 q (n+1)‖) :=
    e621_mainNum_summable a b 0 q hq
  have hTlim : Tendsto (ch6Tail a b 0 q) atTop (𝓝 1) :=
    e621_tail_lim a b 0 q hq hb
  obtain ⟨haT, hdT⟩ :=
    ch6_continuant_tendsto_one (ch6MainNum a b 0 q) (ch6Tail a b 0 q) hTlim hrec hsumu
  have hT0 : ch6Tail a b 0 q 0 = qPochInf (-b*q) q * ch6G a b 0 q := by
    unfold ch6Tail ch6P
    simp
  have hT1 : ch6Tail a b 0 q 1 = qPochInf (-b*q) q * ch6G (a*q) b 0 q := by
    unfold ch6Tail ch6P
    simp
  have hW : qPochInf (-b*q) q ≠ 0 := by
    unfold qPochInf
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : (1:ℂ) - (-b*q)*q^j = 1 + b*q^(j+1) := by ring
    rw [hpow]
    exact hb j
  have hT1ne : ch6Tail a b 0 q 1 ≠ 0 := by
    rw [hT1]
    exact mul_ne_zero hW hG
  have hratio : ch6Tail a b 0 q 0 / ch6Tail a b 0 q 1 =
      ch6G a b 0 q / ch6G (a*q) b 0 q := by
    rw [hT0, hT1]
    rw [mul_div_mul_left _ _ hW]
  have hlim := haT.div hdT hT1ne
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [one_mul]
  constructor
  · exact hdT.eventually_ne hT1ne
  · exact hlim
