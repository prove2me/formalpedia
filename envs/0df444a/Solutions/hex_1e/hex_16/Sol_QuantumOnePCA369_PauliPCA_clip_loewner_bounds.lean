-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.clip_loewner_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:30.518676+00:00
-- url     : https://prove2.me/submissions/b965a143-e283-432c-aec3-ea2de856b4f5

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.CLaux
open QuantumOnePCA369.PauliPCA
lemma clip_continuous (μ : ℝ) : Continuous (clip μ) := by
  unfold clip
  exact continuous_const.min (continuous_id.max continuous_const)
lemma clip_upper (μ x : ℝ) (hμ : 0 < μ) : x - clip μ x ≤ 1 / μ * (x * x) := by
  unfold clip
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  have h0 : 0 ≤ 1 / μ * (x * x) := by positivity
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1, sub_self]; exact h0
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]; linarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ]
    nlinarith [sq_nonneg (x - μ)]
lemma clip_lower (μ x : ℝ) (hμ : 0 < μ) : -(1 / μ * (x * x)) ≤ x - clip μ x := by
  unfold clip
  have h0 : 0 ≤ 1 / μ * (x * x) := mul_nonneg (by positivity) (mul_self_nonneg x)
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1, sub_self]; linarith
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]
      have : -(x * x) ≤ μ * (x + μ) := by nlinarith [sq_nonneg (x + μ)]
      rw [div_mul_eq_mul_div, one_mul, ← neg_div, div_le_iff₀ hμ]
      nlinarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]; linarith
theorem clip_loewner {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) :
    -((1 / μ) • (X * X)) ≤ X - cfc (clip μ) X ∧ X - cfc (clip μ) X ≤ (1 / μ) • (X * X) := by
  have hXs : IsSelfAdjoint X := hX
  have hc := (clip_continuous μ).continuousOn (s := spectrum ℝ X)
  have e1 : X - cfc (clip μ) X = cfc (fun x => x - clip μ x) X := by
    rw [cfc_sub (fun x => x) (clip μ) X, cfc_id' ℝ X]
  have e2 : (1 / μ) • (X * X) = cfc (fun x => 1 / μ * (x * x)) X := by
    rw [cfc_const_mul (1 / μ) (fun x => x * x) X, cfc_mul (fun x => x) (fun x => x) X,
      cfc_id' ℝ X]
  have e3 : -((1 / μ) • (X * X)) = cfc (fun x => -(1 / μ * (x * x))) X := by
    rw [cfc_neg (fun x => 1 / μ * (x * x)) X, e2]
  rw [e1, e3, e2]
  constructor
  · exact cfc_mono (fun x _ => clip_lower μ x hμ)
  · exact cfc_mono (fun x _ => clip_upper μ x hμ)
end QuantumOnePCA369.PauliPCA.CLaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → ∀ μ : ℝ, 0 < μ →
      -((1 / μ) • (X * X)) ≤ X - cfc (clip μ) X ∧ X - cfc (clip μ) X ≤ (1 / μ) • (X * X) := by
  intro d X hX μ hμ
  exact QuantumOnePCA369.PauliPCA.CLaux.clip_loewner X hX μ hμ
