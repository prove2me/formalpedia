-- Prove2me | solution 1 for SigmoidWire.theorem_4_1_middle
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:53:01.498323+00:00
-- url     : https://prove2.me/submissions/6b195b30-cd1f-45e0-8413-1bccef04de91

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace SigmoidWire

/-- **Proof of Theorem 4.1, the middle layer: `|V_k(x) − I[|x| ≥ k]| ≤ 1/(10n)`.**

J. Li, D. Reichman, R. Williams, T. Wu, *New Gate, Weight and Wire Complexity Bounds for Sigmoid
Neural Networks*, STOC 2027 submission (manuscript sha256 2d6ef7af…), proof of Theorem 4.1, p.18
(PDF p.20). With `γ = 1/6`, `Sigmoid_sum(x) = Sigmoid(|x|/n)`, `A := ⌈(2n/γ) ln(10n)⌉`,
`τ_k := Sigmoid((k − 1/2)/n)` and `V_k(x) := Sigmoid(A · (Sigmoid_sum(x) − τ_k))`: if `|x| ≥ k` then
`Sigmoid_sum(x) − τ_k ≥ Sigmoid(k/n) − Sigmoid((k − 1/2)/n) ≥ γ/(2n)` and
`V_k(x) ≥ Sigmoid(ln(10n)) = 1 − 1/(10n+1) ≥ 1 − 1/(10n)`; otherwise `V_k(x) ≤ Sigmoid(−ln(10n)) ≤ 1/(10n)`.

**Formalization Note.** `V_k(x)` depends on `x` only through `m = |x|`, so the statement is made
for every `m ∈ {0, …, n}`; `I[m ≥ k]` is `if k ≤ m then 1 else 0`; `ln` is `Real.log`; `⌈·⌉` is
`Int.ceil`. -/
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (m : ℕ) (hmn : m ≤ n) :
    let γ : ℝ := 1 / 6
    let A : ℝ := (⌈(2 * (n : ℝ) / γ) * Real.log (10 * n)⌉ : ℤ)
    let τ : ℝ := Real.sigmoid (((k : ℝ) - 1 / 2) / n)
    let V : ℝ := Real.sigmoid (A * (Real.sigmoid ((m : ℝ) / n) - τ))
    (k ≤ m → γ / (2 * n) ≤ Real.sigmoid ((k : ℝ) / n) - τ ∧
      Real.sigmoid ((k : ℝ) / n) - τ ≤ Real.sigmoid ((m : ℝ) / n) - τ ∧
      Real.sigmoid (Real.log (10 * n)) ≤ V) ∧
    (m < k → V ≤ Real.sigmoid (-Real.log (10 * n))) ∧
    Real.sigmoid (Real.log (10 * n)) = 1 - 1 / (10 * (n : ℝ) + 1) ∧
    1 - 1 / (10 * (n : ℝ) + 1) ≥ 1 - 1 / (10 * (n : ℝ)) ∧
    Real.sigmoid (-Real.log (10 * n)) ≤ 1 / (10 * (n : ℝ)) ∧
    |V - (if k ≤ m then 1 else 0)| ≤ 1 / (10 * (n : ℝ))  := by
  intro γ A τ V
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hs1 : Real.sigmoid 1 < 0.74 := by
    rw [Real.sigmoid_def]
    have he : (0.36 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg]
      have := Real.exp_one_lt_d9
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hs0 : (1 : ℝ) / 2 ≤ Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
  have hder : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (b - a) / 6 ≤ Real.sigmoid b - Real.sigmoid a := by
    intro a b ha hab hb
    rcases hab.eq_or_lt with h | h
    · subst h; simp
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope Real.sigmoid (fun x => Real.sigmoid x * (1 - Real.sigmoid x)) h
        (fun x _ => (Real.hasDerivAt_sigmoid x).continuousAt.continuousWithinAt) (fun x _ => Real.hasDerivAt_sigmoid x)
      have hc0 : 0 ≤ c := ha.trans hc.1.le
      have hc1 : c ≤ 1 := hc.2.le.trans hb
      have h1 : (1 : ℝ) / 2 ≤ Real.sigmoid c := hs0.trans (Real.sigmoid_le hc0)
      have h2 : Real.sigmoid c ≤ 0.74 := (Real.sigmoid_le hc1).trans hs1.le
      have h3 : (1 : ℝ) / 6 ≤ Real.sigmoid c * (1 - Real.sigmoid c) := by nlinarith
      have hba : 0 < b - a := by linarith
      have : Real.sigmoid c * (1 - Real.sigmoid c) * (b - a) = Real.sigmoid b - Real.sigmoid a := by
        rw [hcd]; field_simp
      nlinarith
  have hlog0 : 0 ≤ Real.log (10 * n) := Real.log_nonneg (by linarith)
  have hA : (2 * (n : ℝ) / γ) * Real.log (10 * n) ≤ A := Int.le_ceil _
  have hγ : (2 * (n : ℝ) / γ) = 12 * n := by simp only [γ]; ring
  rw [hγ] at hA
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 1 / (12 * (n : ℝ)) ≤ Real.sigmoid b - Real.sigmoid a → True := fun _ _ _ _ _ _ => trivial
  have hup : (1 : ℝ) / (12 * n) ≤ Real.sigmoid ((k : ℝ) / n) - τ := by
    have := hder (((k : ℝ) - 1 / 2) / n) ((k : ℝ) / n) (by apply div_nonneg <;> linarith)
      (div_le_div_of_nonneg_right (by linarith) hN.le) ((div_le_one hN).2 hkn')
    have e : ((k : ℝ) / n - ((k : ℝ) - 1 / 2) / n) / 6 = 1 / (12 * n) := by field_simp; ring
    rw [e] at this
    exact this
  have hlow : (1 : ℝ) / (12 * n) ≤ τ - Real.sigmoid (((k : ℝ) - 1) / n) := by
    have := hder (((k : ℝ) - 1) / n) (((k : ℝ) - 1 / 2) / n) (by apply div_nonneg <;> linarith)
      (div_le_div_of_nonneg_right (by linarith) hN.le) (by rw [div_le_one hN]; linarith)
    have e : (((k : ℝ) - 1 / 2) / n - ((k : ℝ) - 1) / n) / 6 = 1 / (12 * n) := by field_simp; ring
    rw [e] at this
    exact this
  have hs_log : Real.sigmoid (Real.log (10 * n)) = 1 - 1 / (10 * (n : ℝ) + 1) := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    ring
  have hs_neglog : Real.sigmoid (-Real.log (10 * n)) = 1 / (10 * (n : ℝ) + 1) := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_log (by positivity)]
    rw [one_div]; congr 1; ring
  have hs_neglog_le : Real.sigmoid (-Real.log (10 * n)) ≤ 1 / (10 * (n : ℝ)) := by
    rw [hs_neglog]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hcase1 : ∀ hkm : k ≤ m, Real.sigmoid (Real.log (10 * n)) ≤ V := by
    intro hkm
    have h1 : Real.sigmoid ((k : ℝ) / n) ≤ Real.sigmoid ((m : ℝ) / n) :=
      Real.sigmoid_le (div_le_div_of_nonneg_right (by exact_mod_cast hkm) hN.le)
    have h2 : 1 / (12 * (n : ℝ)) ≤ Real.sigmoid ((m : ℝ) / n) - τ := by linarith
    apply Real.sigmoid_le
    have h3 : 12 * (n : ℝ) * Real.log (10 * n) * (1 / (12 * (n : ℝ))) = Real.log (10 * n) := by field_simp
    calc Real.log (10 * n) = 12 * (n : ℝ) * Real.log (10 * n) * (1 / (12 * (n : ℝ))) := h3.symm
      _ ≤ A * (Real.sigmoid ((m : ℝ) / n) - τ) := by
          apply mul_le_mul hA h2 (by positivity) (le_trans (by positivity) hA)
  have hcase2 : m < k → V ≤ Real.sigmoid (-Real.log (10 * n)) := by
    intro hmk
    have h1 : Real.sigmoid ((m : ℝ) / n) ≤ Real.sigmoid (((k : ℝ) - 1) / n) :=
      Real.sigmoid_le (div_le_div_of_nonneg_right (by
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
        linarith) hN.le)
    have h2 : Real.sigmoid ((m : ℝ) / n) - τ ≤ -(1 / (12 * (n : ℝ))) := by linarith
    apply Real.sigmoid_le
    have hApos : 0 ≤ A := le_trans (by positivity) hA
    calc A * (Real.sigmoid ((m : ℝ) / n) - τ) ≤ A * (-(1 / (12 * (n : ℝ)))) := mul_le_mul_of_nonneg_left h2 hApos
      _ ≤ (12 * (n : ℝ) * Real.log (10 * n)) * (-(1 / (12 * (n : ℝ)))) :=
          mul_le_mul_of_nonpos_right hA (by have : 0 < 1 / (12 * (n : ℝ)) := by positivity
                                            linarith)
      _ = -Real.log (10 * n) := by field_simp
  refine ⟨fun hkm => ⟨?_, ?_, hcase1 hkm⟩, hcase2, hs_log, ?_, hs_neglog_le, ?_⟩
  · simp only [γ]
    have : (1 / 6 : ℝ) / (2 * n) = 1 / (12 * n) := by field_simp; ring
    rw [this]; exact hup
  · have h1 : Real.sigmoid ((k : ℝ) / n) ≤ Real.sigmoid ((m : ℝ) / n) :=
      Real.sigmoid_le (div_le_div_of_nonneg_right (by exact_mod_cast hkm) hN.le)
    linarith
  · rw [ge_iff_le]
    have : 1 / (10 * (n : ℝ) + 1) ≤ 1 / (10 * (n : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      have h1 := hcase1 hkm
      have h2 := Real.sigmoid_lt_one (A * (Real.sigmoid ((m : ℝ) / n) - τ))
      rw [abs_le]
      have : 1 / (10 * (n : ℝ) + 1) ≤ 1 / (10 * (n : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : 0 < 1 / (10 * (n : ℝ)) := by positivity
      constructor <;> simp only [V] at * <;> linarith
    · rw [if_neg hkm]
      have h1 := hcase2 (by omega)
      have h2 := Real.sigmoid_pos (A * (Real.sigmoid ((m : ℝ) / n) - τ))
      rw [abs_le]
      have h4 : 0 < 1 / (10 * (n : ℝ)) := by positivity
      constructor <;> simp only [V] at * <;> linarith


end SigmoidWire

