-- Prove2me | solution 2 for abc_conjecture_strong
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-12T21:07:22.20072+00:00
-- url     : https://prove2.me/submissions/e72196ff-693b-4558-b3a2-99f2172eb59e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b6.hex_53.Thm_abc_conjecture

-- The exceptional set of abc_conjecture is finite. Its sum of c-values bounds K.
-- Outside it, c <= rad^(1+ε); inside it, c < K <= K * rad^(1+ε) since rad >= 1.
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ,
        0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + ε) := by
  have hfin := abc_conjecture ε hε
  refine ⟨2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ), by positivity, ?_⟩
  intro a b c ha hb hc hab hbc hac habc
  have hR : (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) = (radical (a * b * c) : ℝ) := by
    unfold radical
    push_cast
    rfl
  rw [hR]
  have hrad : 1 ≤ radical (a * b * c) :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hR1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast hrad
  have hpow : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hR1 (by linarith)
  have hsum_nonneg : 0 ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
    Finset.sum_nonneg fun t _ => by positivity
  by_cases hmem : (a, b, c) ∈ hfin.toFinset
  · have hle : (c : ℝ) ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
      Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => (t.2.2 : ℝ))
        (fun t _ => by positivity) hmem
    nlinarith
  · have hnot : ¬ ((c : ℝ) > (radical (a * b * c) : ℝ) ^ (1 + ε)) := fun h =>
      hmem ((Set.Finite.mem_toFinset hfin).mpr ⟨ha, hb, hc, hab, hbc, hac, habc, h⟩)
    push_neg at hnot
    nlinarith
