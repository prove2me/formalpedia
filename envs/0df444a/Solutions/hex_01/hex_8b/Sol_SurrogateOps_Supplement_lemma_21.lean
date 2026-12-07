-- Prove2me | solution 1 for SurrogateOps.Supplement.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:40:24.506317+00:00
-- url     : https://prove2.me/submissions/e81e154d-432e-4140-ba2a-5468c90e076e

import Mathlib
import Definitions.hex_46.hex_5a.Def_SurrogateOps_FunAccAt
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear

namespace SurrogateOps.Supplement

/-- **Lemma 21.** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through
Operations on Sub-models, arXiv:2112.08411v1, Lemma 21 and its proof, p.13 (standing assumptions of §4
and the bound `M_{1/f₂}(x0)`, p.12).
If `f₂ ∈ C⁰`, `{f̃_{2,Δ}}` provides order-`N^f_2` function accuracy of `f₂` at/near `x0` with constant
`κ^f_2(x0)` and `N^f_2 > 0`, then (a) a `Δ₀ ∈ (0, Δ̄]` with `1 - Δ₀^{N^f_2} M_{1/f₂}(x0) κ^f_2(x0) > 0`
exists, and (b) for every such `Δ₀` the class `{1/f̃_{2,Δ}}_{(0,Δ₀]}` is uniformly bounded at/near `x0`
by `M̃_{1/f̃₂}(x0) = M_{1/f₂}(x0) / (1 - Δ₀^{N^f_2} M_{1/f₂}(x0) κ^f_2(x0))`.

**Formalization Note.** The page's "we can choose a sufficiently small `Δ̄`" is (a) together with (b),
where `Δ₀` is the chosen `Δ̄`; the inequality is the one the proof imposes. `hne` is the standing
assumption of §4 (`f₂(x) ≠ 0`, `f̃_{2,Δ}(x) ≠ 0` on `B_Δ(x0)`), and `M` is `M_{1/f₂}(x0)`, a bound of
`|1/f₂|` on `B_Δ̄(x0)` (p.12), stated as a hypothesis. -/
theorem lemma_21_p2o_stage3 {d : ℕ} (f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar N₂ κ₂ M : ℝ)
    (hΔbar : 0 < Δbar) (hf₂ : Continuous f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hM : ∀ x ∈ Metric.closedBall x0 Δbar, |1 / f₂ x| ≤ M)
    (hN₂ : 0 < N₂) :
    (∃ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1) ∧
    (FunAccAt f₂ fm₂ x0 Δbar N₂ κ₂ →
      ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1 →
        ∀ Δ ∈ Set.Ioc 0 Δ₀, |1 / fm₂ Δ x0| ≤ M / (1 - Δ₀ ^ N₂ * M * κ₂)) ∧
    (FunAccNear f₂ fm₂ x0 Δbar N₂ κ₂ →
      ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1 →
        ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ x ∈ Metric.closedBall x0 Δ,
          |1 / fm₂ Δ x| ≤ M / (1 - Δ₀ ^ N₂ * M * κ₂)) := by
            have key : ∀ a b ε : ℝ, a ≠ 0 → b ≠ 0 → |1 / a| ≤ M → |a - b| ≤ ε → M * ε < 1 →
                |1 / b| ≤ M / (1 - M * ε) := by
              intro a b ε ha hb haM hab hε
              have ha' : 0 < |a| := abs_pos.2 ha
              have hb' : 0 < |b| := abs_pos.2 hb
              rw [abs_div, abs_one] at haM ⊢
              have h1 : 1 ≤ M * |a| := by
                rw [div_le_iff₀ ha'] at haM; linarith
              have hM0 : 0 ≤ M := le_trans (by positivity) haM
              rw [div_le_div_iff₀ hb' (by linarith)]
              have h2 : |a| - |b| ≤ |a - b| := abs_sub_abs_le_abs_sub a b
              have h3 : M * (|a| - |b|) ≤ M * ε := mul_le_mul_of_nonneg_left (h2.trans hab) hM0
              nlinarith
            have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
            have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x0 hx0)
            refine ⟨?_, ?_, ?_⟩
            · by_cases hMk : M * κ₂ ≤ 0
              · refine ⟨Δbar, ⟨hΔbar, le_rfl⟩, ?_⟩
                have : 0 < Δbar ^ N₂ := Real.rpow_pos_of_pos hΔbar _
                rw [mul_assoc]
                nlinarith
              · rw [not_le] at hMk
                set t : ℝ := (1 / (2 * (M * κ₂))) ^ (1 / N₂) with ht
                have htpos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
                refine ⟨min Δbar t, ⟨lt_min hΔbar htpos, min_le_left _ _⟩, ?_⟩
                have h1 : (min Δbar t) ^ N₂ ≤ t ^ N₂ :=
                  Real.rpow_le_rpow (le_min hΔbar.le htpos.le) (min_le_right _ _) hN₂.le
                have h2 : t ^ N₂ = 1 / (2 * (M * κ₂)) := by
                  rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel hN₂.ne', Real.rpow_one]
                rw [h2] at h1
                rw [mul_assoc]
                have h3 : (min Δbar t) ^ N₂ * (M * κ₂) ≤ 1 / (2 * (M * κ₂)) * (M * κ₂) :=
                  mul_le_mul_of_nonneg_right h1 hMk.le
                have h4 : 1 / (2 * (M * κ₂)) * (M * κ₂) = 1 / 2 := by field_simp; exact div_self hMk.ne'
                linarith
            · rintro ⟨-, hκ, hacc⟩ Δ₀ hΔ₀ hc Δ hΔ
              have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀.2⟩
              have hx : x0 ∈ Metric.closedBall x0 Δ := Metric.mem_closedBall_self hΔ.1.le
              have hpow : Δ ^ N₂ ≤ Δ₀ ^ N₂ := Real.rpow_le_rpow hΔ.1.le hΔ.2 hN₂.le
              have e : Δ₀ ^ N₂ * M * κ₂ = M * (κ₂ * Δ₀ ^ N₂) := by ring
              rw [e] at hc ⊢
              exact key _ _ _ (hne Δ hΔ' x0 hx).1 (hne Δ hΔ' x0 hx).2 (hM x0 hx0)
                ((hacc Δ hΔ').trans (mul_le_mul_of_nonneg_left hpow hκ)) hc
            · rintro ⟨-, hκ, hacc⟩ Δ₀ hΔ₀ hc Δ hΔ x hx
              have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀.2⟩
              have hxb : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ'.2 hx
              have hpow : Δ ^ N₂ ≤ Δ₀ ^ N₂ := Real.rpow_le_rpow hΔ.1.le hΔ.2 hN₂.le
              have e : Δ₀ ^ N₂ * M * κ₂ = M * (κ₂ * Δ₀ ^ N₂) := by ring
              rw [e] at hc ⊢
              exact key _ _ _ (hne Δ hΔ' x hx).1 (hne Δ hΔ' x hx).2 (hM x hxb)
                ((hacc Δ hΔ' x hx).trans (mul_le_mul_of_nonneg_left hpow hκ)) hc

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.lemma_21_p2o_stage3 := @SurrogateOps.Supplement.lemma_21_p2o_stage3
