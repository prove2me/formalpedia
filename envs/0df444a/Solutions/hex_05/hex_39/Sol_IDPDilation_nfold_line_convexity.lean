-- Prove2me | solution 1 for IDPDilation.nfold_line_convexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:20.311541+00:00
-- url     : https://prove2.me/submissions/10520299-c761-4739-b976-c959d9fe8398

import Theorems.hex_8f.hex_f7.Thm_FourBlockIP_FPT_lemma_5
import Theorems.hex_27.hex_45.Thm_IDPDilation_proposition_7_sufficiency

open FourBlockIP.FPT

lemma nlc_closed (r s delta : ℕ) : ClosedUnderInvertingColumns (nfold r s delta) := by
  classical
  intro m n A hA jc
  obtain ⟨k, width, B, D, hB, hD, er, ec, her1, her2, hec, hAeq⟩ := hA
  let flip : (Σ i : Fin k, Fin (width i)) → ℤ → ℤ := fun col v => if ec col = jc then -v else v
  refine ⟨k, width, fun i q j => flip ⟨i, j⟩ (B i q j), fun i q j => flip ⟨i, j⟩ (D i q j),
    ?_, ?_, er, ec, her1, her2, hec, ?_⟩
  · intro i q j; simp only [flip]; split_ifs <;> simp [hB i q j]
  · intro i q j; simp only [flip]; split_ifs <;> simp [hD i q j]
  · intro row col
    have e := hAeq row col
    simp only [invertColumn]
    rcases row with q | ⟨i, q⟩
    · simp only at e ⊢; rw [e]
    · obtain ⟨i', j'⟩ := col
      simp only at e ⊢
      by_cases h : i' = i
      · subst h; simp only [dite_true] at e ⊢; rw [e]
      · simp only [dif_neg h] at e ⊢; rw [e]; simp

theorem solution : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ,
    0 < M ∧ M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (f : SepConvexExt n) (b : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f b M) {z | castVec z ∈ L} := by
  obtain ⟨c, hc⟩ := FourBlockIP.FPT.lemma_5
  refine ⟨c, fun r s delta => ?_⟩
  obtain ⟨M, hM0, hMle, hIDP⟩ := hc r s delta
  exact ⟨M, hM0, hMle, fun m n A hA f b L hL =>
    IDPDilation.proposition_7_sufficiency (nfold r s delta) M hM0 hIDP (nlc_closed r s delta)
      A hA f b L hL⟩
