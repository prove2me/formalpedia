-- Prove2me | solution 1 for EqualPay.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:53.641481+00:00
-- url     : https://prove2.me/submissions/9d6e44b0-732b-4cf4-8529-75f6ddd8d6a1

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg

set_option autoImplicit false
open EqualPay


lemma sSup_eq_zero_of_forall42 (s : Set ℝ) (h : ∀ v ∈ s, v = 0) : sSup s = 0 := by
  rcases s.eq_empty_or_nonempty with hs | ⟨v, hv⟩
  · simp [hs]
  · have : s = {0} := by
      ext x; constructor
      · intro hx; simp [h x hx]
      · intro hx; simp at hx; subst hx; simpa [h v hv] using hv
    simp [this]

theorem solution :
    ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ m : ℕ,
      ∀ (A : QueryAlg n m) (σ : DemandRule m), σ.IsValid →
        (∀ I : Instance n m, I.IsValid → A.QueriesAtMost σ I ((n + m) ^ d)) →
        ∃ I : Instance n m, I.IsValid ∧ IsXOS I.f ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) I.outValue * ⌊(n : ℝ) ^ ((1 : ℝ) / 7)⌋₊ ≤
            8 * I.OPTunc ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) I.outValue * ⌊(n : ℝ) ^ ((1 : ℝ) / 7)⌋₊ ≤
            8 * I.OPTeq := by
  intro d
  refine ⟨0, fun n _ => ⟨0, fun A σ _ _ => ?_⟩⟩
  let I : Instance n 0 := ⟨fun j => Fin.elim0 j, fun _ => 0, fun _ => 0⟩
  have hout : ∀ α, I.outValue α = 0 := by
    intro α
    unfold Instance.outValue Instance.bestValue
    split_ifs
    · apply sSup_eq_zero_of_forall42
      rintro v ⟨S, -, rfl⟩
      simp [Instance.principalUtil, I]
    · rfl
  have hexp : ∀ μ : PMF (Option (Fin n → ℝ)), expectedOut μ I.outValue = 0 := by
    intro μ
    unfold expectedOut
    have : ∀ o : Option (Fin n → ℝ),
        (μ o).toReal * (match o with | some α => I.outValue α | none => 0) = 0 := by
      intro o; cases o <;> simp [hout]
    exact (tsum_congr this).trans tsum_zero
  have hunc : I.OPTunc = 0 := by
    unfold Instance.OPTunc
    apply sSup_eq_zero_of_forall42
    rintro v ⟨α, S, -, -, rfl⟩
    simp [Instance.principalUtil, I]
  have heq : I.OPTeq = 0 := by
    unfold Instance.OPTeq
    apply sSup_eq_zero_of_forall42
    rintro v ⟨α, S, -, -, -, rfl⟩
    simp [Instance.principalUtil, I]
  refine ⟨I, ⟨⟨fun _ => le_rfl, fun _ _ _ => le_rfl, rfl⟩, fun _ => zero_le_one⟩, ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, fun _ _ => 0, fun _ _ => le_rfl, fun S => ?_⟩
    simp [I]
  · rw [hexp, hunc]; simp
  · rw [hexp, heq]; simp
