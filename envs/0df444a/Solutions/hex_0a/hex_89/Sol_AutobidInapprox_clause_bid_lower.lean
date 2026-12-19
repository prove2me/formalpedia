-- Prove2me | solution 1 for AutobidInapprox.clause_bid_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:14:11.570258+00:00
-- url     : https://prove2.me/submissions/b0ae63ee-7a0d-4d8e-885d-97f331495073

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) (ε μ : ℝ) (hε : 0 < 1 + ε) (hM : 0 < I.M)
    (hv : I.val i j = (1 + ε) / I.M) (hsafe : (1 - μ) * I.M / (1 + ε) ≤ m i) :
    1 - μ ≤ I.bid m i j ∧
      (∀ i', i' ≠ i → 1 - μ ≤ I.highestOther m i' j) := by
  have hb : 1 - μ ≤ I.bid m i j := by
    unfold Instance.bid
    rw [hv]
    have h1 : (1 - μ) * I.M / (1 + ε) * ((1 + ε) / I.M) = 1 - μ := by
      field_simp
    have hk : 0 ≤ (1 + ε) / I.M := div_nonneg hε.le hM.le
    calc 1 - μ = (1 - μ) * I.M / (1 + ε) * ((1 + ε) / I.M) := h1.symm
      _ ≤ m i * ((1 + ε) / I.M) := mul_le_mul_of_nonneg_right hsafe hk
  refine ⟨hb, fun i' hi' => hb.trans ?_⟩
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_erase.2 ⟨fun h => hi' h.symm, Finset.mem_univ _⟩, le_rfl⟩)
