-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.clip_square_and_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:50.409713+00:00
-- url     : https://prove2.me/submissions/b249a284-c968-4d2a-9161-ec214a02c0f5

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.QCaux
open QuantumOnePCA369.PauliPCA
lemma clip_continuous (μ : ℝ) : Continuous (clip μ) := by
  unfold clip
  exact continuous_const.min (continuous_id.max continuous_const)
lemma clip_sq_le (μ x : ℝ) (hμ : 0 ≤ μ) : clip μ x * clip μ x ≤ x * x := by
  unfold clip
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1]
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]; nlinarith
lemma clip_abs_le (μ x : ℝ) (hμ : 0 ≤ μ) : |clip μ x| ≤ μ := by
  unfold clip
  rw [abs_le]; constructor
  · exact le_min (by linarith) (le_max_right _ _)
  · exact min_le_left _ _
theorem clip_square {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (μ : ℝ)
    (hμ : 0 ≤ μ) :
    (cfc (clip μ) X).IsHermitian ∧ cfc (clip μ) X * cfc (clip μ) X ≤ X * X ∧
      ‖cfc (clip μ) X‖ ≤ μ := by
  have hXs : IsSelfAdjoint X := hX
  have hc := (clip_continuous μ).continuousOn (s := spectrum ℝ X)
  refine ⟨?_, ?_, ?_⟩
  · exact (cfc_predicate (clip μ) X : IsSelfAdjoint (cfc (clip μ) X))
  · have e1 : cfc (clip μ) X * cfc (clip μ) X = cfc (fun x : ℝ => clip μ x * clip μ x) X := by
      rw [cfc_mul (fun x : ℝ => clip μ x) (fun x : ℝ => clip μ x) X]
    have e2 : X * X = cfc (fun x : ℝ => x * x) X := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) X, cfc_id' ℝ X]
    rw [e1, e2]
    exact cfc_mono (fun x _ => clip_sq_le μ x hμ)
  · have := norm_cfc_le (𝕜 := ℝ) (A := Matrix (Fin d) (Fin d) ℂ) (f := clip μ) (a := X) hμ
      (fun x _ => by rw [Real.norm_eq_abs]; exact clip_abs_le μ x hμ)
    exact this
end QuantumOnePCA369.PauliPCA.QCaux
open scoped Matrix.Norms.L2Operator MatrixOrder in
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → ∀ μ : ℝ, 0 ≤ μ → (cfc (clip μ) X).IsHermitian ∧ cfc (clip μ) X * cfc (clip μ) X ≤ X * X ∧ ‖cfc (clip μ) X‖ ≤ μ := by
  intro d X hX μ hμ
  exact QuantumOnePCA369.PauliPCA.QCaux.clip_square X hX μ hμ
