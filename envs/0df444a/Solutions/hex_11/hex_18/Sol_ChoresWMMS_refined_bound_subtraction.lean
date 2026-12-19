-- Prove2me | solution 1 for ChoresWMMS.refined_bound_subtraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:25.465254+00:00
-- url     : https://prove2.me/submissions/067b4c1e-4ca6-4e35-a276-b16d473efc94

import Theorems.hex_c2.hex_ba.Thm_ChoresWMMS_claim_3

open ChoresWMMS Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ numGroups I)
    (S : Finset (Fin m))
    (hS : ∀ e ∈ S, e ∈ lifeWindow I own del i₁ ∧ e ∈ lifeWindow I own del i₂ ∧
      own e = some (del i₁)) :
    (∀ e ∈ S, I.v (del i₁) e ≤ I.v (del i₂) e - I.v (del i₁) e) ∧
    I.cost (del i₁) S ≤ I.cost (del i₂) S - I.cost (del i₁) S ∧
    2 * I.cost (del i₁) S ≤ I.cost (del i₂) S := by
  have hpt : ∀ e ∈ S, 2 * I.v (del i₁) e ≤ I.v (del i₂) e := fun e he =>
    claim_3 I hI own hrun del hdel i₁ i₂ h1 h12 h2 e (hS e he).1 (hS e he).2.1 (hS e he).2.2
  have hsum : 2 * I.cost (del i₁) S ≤ I.cost (del i₂) S := by
    unfold Instance.cost
    rw [mul_sum]
    exact sum_le_sum hpt
  refine ⟨fun e he => by linarith [hpt e he], by linarith, hsum⟩
