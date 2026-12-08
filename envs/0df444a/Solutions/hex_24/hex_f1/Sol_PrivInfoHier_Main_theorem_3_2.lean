-- Prove2me | solution 1 for PrivInfoHier.Main.theorem_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T18:07:40.211721+00:00
-- url     : https://prove2.me/submissions/8b5d6399-bbaa-495b-84df-d8daae39ac6e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8f.hex_e1.Thm_PrivInfoHier_Main_b1_capped_safe_filter
import Theorems.hex_36.hex_36.Thm_PrivInfoHier_Main_b1_capped_geometric_clipped_bound
import Theorems.hex_67.hex_7b.Thm_PrivInfoHier_Main_eq_B_9

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal

theorem solution (𝒳 : Type) (nb : 𝒳 → 𝒳 → Prop) (hnd : ∃ x x' : 𝒳, nb x x' ∧ x ≠ x')
    (ℛ : Type) [MeasurableSpace ℛ] [Nonempty ℛ] (ε : ℝ) (hε : 0 < ε) :
    ∃ (𝒴 : Type) (_ : MeasurableSpace 𝒴) (proc : Set.Ioo (0 : ℝ) 1 → Process 𝒳 ℛ 𝒴),
      ∀ (θ : Set.Ioo (0 : ℝ) 1) (δ : ℝ), 0 < δ → δ < 1 →
        (∃ (𝒵 : Type) (_ : MeasurableSpace 𝒵) (μZ : Measure 𝒵) (_ : IsProbabilityMeasure μZ)
            (T : 𝒵 × Path ℛ 𝒴 → ℕ) (N : ℕ),
            Measurable T ∧ (∀ ω, T ω ≤ N) ∧ IsValid (proc θ) nb ε δ μZ T ∧
            IsMechanismLevel (proc θ) T ∧
            ENNReal.ofReal ((1 / θ.1) * ((Real.exp 1 - 1) / Real.exp 1) - δ / θ.1 - 1)
              ≤ filterClippedMean (proc θ) μZ T δ) ∧
        (∀ (𝒵 : Type) [MeasurableSpace 𝒵] (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
            (T : 𝒵 × Path ℛ 𝒴 → ℕ),
            IsSpecLevel T → IsValid (proc θ) nb ε δ μZ T →
            filterClippedMean (proc θ) μZ T δ
              ≤ ENNReal.ofReal (Real.binEntropy δ / (θ.1 * (1 - δ)) + 1)) := by
  classical
  obtain ⟨x₀, x₁, hx, hne⟩ := hnd
  letI : Nonempty 𝒳 := ⟨x₀⟩
  refine ⟨B1Out 𝒳, inferInstance, b1Process 𝒳 ℛ, ?_⟩
  intro θ δ hδ0 hδ1
  constructor
  · let N : ℕ := ⌈1 / θ.1⌉₊
    have hθ := θ.2.1
    have hθ1 := θ.2.2
    have hN : 2 ≤ N := by
      change 1 < ⌈1 / θ.1⌉₊
      rw [Nat.lt_ceil]
      simpa using (one_lt_div hθ).2 hθ1
    let T : Unit × Path ℛ (B1Out 𝒳) → ℕ := fun ω =>
      sInf {k : ℕ | k = N ∨ ∃ j : ℕ, k = j + 1 ∧ (ω.2 j).2.e = true}
    obtain ⟨hm, hlevel, hpure⟩ := b1_capped_safe_filter 𝒳 ℛ θ N hN
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, T, N, hm,
      fun ω => Nat.sInf_le (show N = N ∨ _ from Or.inl rfl), ?_, hlevel, ?_⟩
    · intro A x x' _ S hS
      have h := hpure A x x' trivial S hS
      simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero,
        add_zero] at h
      refine h.trans ((le_add_right (le_refl _)).trans' ?_)
      exact le_mul_of_one_le_left' (by simpa using
        (ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)))
    · refine (ENNReal.ofReal_le_ofReal ?_).trans
        (b1_capped_geometric_clipped_bound 𝒳 ℛ θ N δ hδ0 hδ1)
      have hceil : 1 / θ.1 ≤ (N : ℝ) := Nat.le_ceil _
      have hceil' : (N : ℝ) < 1 / θ.1 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpow : (1 - θ.1) ^ N ≤ (Real.exp 1)⁻¹ := calc
        _ ≤ (Real.exp (-θ.1)) ^ N := pow_le_pow_left₀ (sub_nonneg.mpr hθ1.le)
          (Real.one_sub_le_exp_neg _) _
        _ = Real.exp ((N : ℝ) * (-θ.1)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by
          have := (div_le_iff₀ hθ).mp hceil
          linarith)
        _ = _ := Real.exp_neg _
      have hmean : (Real.exp 1 - 1) / Real.exp 1 ≤ 1 - (1 - θ.1) ^ N := by
        rw [sub_div, div_self (Real.exp_pos 1).ne', one_div]
        linarith
      have htail := mul_le_mul_of_nonneg_left hceil'.le hδ0.le
      have hm' := div_le_div_of_nonneg_right hmean hθ.le
      linarith only [hm', htail, hδ1.le, show δ * (1 / θ.1 + 1) = δ / θ.1 + δ by ring,
        show 1 / θ.1 * ((Real.exp 1 - 1) / Real.exp 1) =
          ((Real.exp 1 - 1) / Real.exp 1) / θ.1 by ring]
  · intro 𝒵 _ μZ _ T hspec hvalid
    obtain ⟨_, hbound, heq, heq', hlast⟩ :=
      eq_B_9 𝒳 ℛ nb ⟨x₀, x₁, hx, hne⟩ θ ε δ hε hδ0 hδ1 𝒵 μZ T hspec hvalid
    rw [heq, heq'] at hbound
    exact hbound.trans (ENNReal.ofReal_le_ofReal (by simpa only [add_comm] using hlast))
