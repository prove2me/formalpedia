-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.zeta_unique_root
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:18:30.99924+00:00
-- url     : https://prove2.me/submissions/a6ed1d9c-2626-4c37-a9f6-fa97dfb6d72a

import Mathlib
import Definitions.hex_d8.hex_d7.Def_RiskBalancingMNL_Supplement_zeta

open Filter Topology

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **The unique root `θ(π)` of `ζ`**, Li & Webster, *Optimizing Risk-balancing Return under
Discrete Choice Models*, SSRN 3959428 (PDF of 2021-11-14), §5.2, p.18: "given `π`, `ζ(θ)`
monotonically decreases in `θ` and … `lim_{θ→0} ζ(θ) = (π/λ)²` and `lim_{θ→∞} ζ(θ) = −∞`. Hence
there exists a unique `θ` that satisfies `ζ(θ) = 0` for any `π`, which we denote with `θ(π)`."

For `λ ∈ (0, 1)` and every real `π`:
1. `ζ` is strictly decreasing on `[0, ∞)`;
2. `ζ(θ) → (π/λ)²` as `θ → 0⁺`;
3. `ζ(θ) → −∞` as `θ → ∞`;
4. `ζ` has exactly one root in `[0, ∞)`;
5. that root is `θ(π)` (`thetaOf`): `θ(π) ≥ 0` and `ζ(θ(π)) = 0`.

**Formalization Note** "Monotonically decreases" is read as strictly decreasing, which the
uniqueness conclusion needs. The domain of `θ` is `[0, ∞)`, the range of `θ` by Lemma 5. -/
theorem solution {n : ℕ} (P : AsymParams n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (π : ℝ) :
    StrictAntiOn (zeta P lam π) (Set.Ici 0) ∧
    Tendsto (zeta P lam π) (𝓝[>] 0) (𝓝 ((π / lam) ^ 2)) ∧
    Tendsto (zeta P lam π) atTop atBot ∧
    (∃! θ : ℝ, 0 ≤ θ ∧ zeta P lam π θ = 0) ∧
    (0 ≤ thetaOf P lam π ∧ zeta P lam π (thetaOf P lam π) = 0) := by
      have key : ∀ b : ℝ, 0 < b → ∀ c s1 s2 : ℝ, 0 ≤ s1 → s1 ≤ s2 →
          (1 / b - s2) * Real.exp (-(b * (c - s2))) ≤ (1 / b - s1) * Real.exp (-(b * (c - s1))) := by
        intro b hb c s1 s2 hs1 hs12
        set t := b * (s2 - s1) with ht
        have ht0 : 0 ≤ t := mul_nonneg hb.le (by linarith)
        have hE : Real.exp (-(b * (c - s2))) = Real.exp (-(b * (c - s1))) * Real.exp t := by
          rw [← Real.exp_add]; congr 1; rw [ht]; ring
        rw [hE]
        have hEpos := Real.exp_pos (-(b * (c - s1)))
        have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
        have h2 : Real.exp t * (1 - t) ≤ 1 := by
          have := Real.add_one_le_exp (-t)
          have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos t]
        have hu : b * s1 ≥ 0 := mul_nonneg hb.le hs1
        -- (1 - b s2) e^t ≤ 1 - b s1
        have main : (1 - b * s2) * Real.exp t ≤ 1 - b * s1 := by
          have hs2 : b * s2 = b * s1 + t := by rw [ht]; ring
          rw [hs2]
          nlinarith [mul_le_mul_of_nonneg_right (show 1 - b * s1 ≤ 1 by linarith)
            (show 0 ≤ Real.exp t - 1 by linarith)]
        have main' : (1 / b - s2) * Real.exp t ≤ 1 / b - s1 := by
          have e1 : (1 / b - s2) = (1 - b * s2) / b := by field_simp
          have e2 : (1 / b - s1) = (1 - b * s1) / b := by field_simp
          rw [e1, e2, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right main hb.le
        calc (1 / b - s2) * (Real.exp (-(b * (c - s1))) * Real.exp t)
            = ((1 / b - s2) * Real.exp t) * Real.exp (-(b * (c - s1))) := by ring
          _ ≤ (1 / b - s1) * Real.exp (-(b * (c - s1))) :=
              mul_le_mul_of_nonneg_right main' hEpos.le
      have sumanti : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
          (∑ i, Real.exp (P.aHat i - P.bHat i * P.c i - 1) / P.bHat i *
          (1 / P.bHat i - Real.sqrt ((1 / P.bHat i) ^ 2 + y)) *
          Real.exp (-(P.bHat i * (π / lam - Real.sqrt ((1 / P.bHat i) ^ 2 + y))))) ≤
          (∑ i, Real.exp (P.aHat i - P.bHat i * P.c i - 1) / P.bHat i *
          (1 / P.bHat i - Real.sqrt ((1 / P.bHat i) ^ 2 + x)) *
          Real.exp (-(P.bHat i * (π / lam - Real.sqrt ((1 / P.bHat i) ^ 2 + x))))) := by
        intro x y hx hxy
        apply Finset.sum_le_sum
        intro i _
        have hK : 0 ≤ Real.exp (P.aHat i - P.bHat i * P.c i - 1) / P.bHat i :=
          div_nonneg (Real.exp_pos _).le (P.hb i).le
        rw [mul_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hK
        apply key _ (P.hb i) _ _ _ (Real.sqrt_nonneg _)
        apply Real.sqrt_le_sqrt; linarith
      have hanti : StrictAntiOn (zeta P lam π) (Set.Ici 0) := by
        intro x hx y hy hxy
        have := sumanti x y hx (le_of_lt hxy)
        simp only [zeta]
        linarith
      have hcont : Continuous (zeta P lam π) := by
        unfold zeta
        fun_prop
      have h0 : zeta P lam π 0 = (π / lam) ^ 2 := by
        unfold zeta
        have : ∀ i, Real.sqrt ((1 / P.bHat i) ^ 2 + 0) = 1 / P.bHat i := by
          intro i
          rw [add_zero, Real.sqrt_sq (div_nonneg zero_le_one (P.hb i).le)]
        simp only [this, sub_self, mul_zero, zero_mul, Finset.sum_const_zero]
        ring
      have hle : ∀ θ, 0 ≤ θ → zeta P lam π θ ≤ (π / lam) ^ 2 - θ := by
        intro θ hθ
        have := sumanti 0 θ le_rfl hθ
        have h0' := h0
        unfold zeta at h0' ⊢
        have hs : ∀ i, Real.sqrt ((1 / P.bHat i) ^ 2 + 0) = 1 / P.bHat i := by
          intro i
          rw [add_zero, Real.sqrt_sq (div_nonneg zero_le_one (P.hb i).le)]
        simp only [hs, sub_self, mul_zero, zero_mul, Finset.sum_const_zero] at this
        linarith
      have hT2 : Tendsto (zeta P lam π) atTop atBot := by
        have hb : Tendsto (fun θ : ℝ => (π / lam) ^ 2 + -θ) atTop atBot :=
          tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
        refine tendsto_atBot_mono' atTop ?_ hb
        filter_upwards [eventually_ge_atTop 0] with θ hθ
        have := hle θ hθ
        linarith
      have hT1 : Tendsto (zeta P lam π) (𝓝[>] 0) (𝓝 ((π / lam) ^ 2)) := by
        rw [← h0]
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hex : ∃! θ : ℝ, 0 ≤ θ ∧ zeta P lam π θ = 0 := by
        have hT : 0 ≤ (π / lam) ^ 2 := sq_nonneg _
        have hIVT := intermediate_value_Icc' hT hcont.continuousOn
        have hmem : (0 : ℝ) ∈ Set.Icc (zeta P lam π ((π / lam) ^ 2)) (zeta P lam π 0) := by
          constructor
          · have := hle _ hT; linarith
          · rw [h0]; exact hT
        obtain ⟨θ, ⟨hθ0, _⟩, hθ⟩ := hIVT hmem
        refine ⟨θ, ⟨hθ0, hθ⟩, ?_⟩
        rintro y ⟨hy0, hy⟩
        exact hanti.injOn hy0 hθ0 (hy.trans hθ.symm)
      refine ⟨hanti, hT1, hT2, hex, ?_⟩
      have := Classical.choose_spec hex
      unfold thetaOf
      rw [dif_pos hex]
      exact this.1
