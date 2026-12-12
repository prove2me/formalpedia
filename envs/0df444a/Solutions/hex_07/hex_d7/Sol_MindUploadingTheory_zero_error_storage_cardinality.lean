-- Prove2me | solution 1 for MindUploadingTheory.zero_error_storage_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:16.209497+00:00
-- url     : https://prove2.me/submissions/27452d7b-cfb1-42f4-be71-97cae71f80fd

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

theorem solution
    (n b : ℕ) {Z : Type} [Fintype Z]
    (E : (Fin n → Bool) → Z) (D : Z → Fin n → Bool)
    (hcorrect : ∀ x i, D (E x) i = x i)
    (hcapacity : Fintype.card Z ≤ 2^b) : n ≤ b := by
  have hg : Function.LeftInverse D E := fun x => funext (hcorrect x)
  have hc := Fintype.card_le_of_injective E hg.injective
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hc.trans hcapacity)
