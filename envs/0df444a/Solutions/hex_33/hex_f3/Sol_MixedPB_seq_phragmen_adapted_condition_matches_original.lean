-- Prove2me | solution 1 for MixedPB.seq_phragmen_adapted_condition_matches_original
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:58:04.008597+00:00
-- url     : https://prove2.me/submissions/bbc26d8a-a82a-47fe-85fa-3c57161d7077

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (hle : ∀ i, ℓ i ≤ t) :
    (∀ q : P, ∀ s, t ≤ s →
      ∑ i ∈ supporters I q, max 0 (s - ℓ i) = ∑ i ∈ supporters I q, (s - ℓ i)) ∧
    (∀ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i) ≤ t) ∧
    (∀ q : P, ∀ s, t ≤ s →
      ∑ i ∈ supporters I q, max 0 (s - (if i ∈ supporters I p then max (ℓ i) t else ℓ i))
        = ∑ i ∈ supporters I q, (s - (if i ∈ supporters I p then max (ℓ i) t else ℓ i))) := by
  have hnew : ∀ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i) ≤ t := by
    intro i
    split_ifs
    · exact max_le (hle i) le_rfl
    · exact hle i
  refine ⟨fun q s hs => ?_, hnew, fun q s hs => ?_⟩
  · exact Finset.sum_congr rfl fun i _ => max_eq_right (by linarith [hle i])
  · exact Finset.sum_congr rfl fun i _ => max_eq_right (by linarith [hnew i])
