-- Prove2me | Definitions.hex_a3.hex_35.Def_COAICombinatoricsContingencyTablesTransportIntegerLeafTransport
-- name    : COAICombinatoricsContingencyTablesTransportIntegerLeafTransport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:08:24.547035+00:00
-- url     : https://prove2.me/theorems/a3351882-2bcb-56ac-a41e-80904b6350c0
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportIntegerLeafTransport
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_b0.hex_38.Def_COAICombinatoricsContingencyTablesTransportIntegerPairRecursion
import Definitions.hex_8e.hex_b3.Def_COAICombinatoricsContingencyTablesTransportSignedTransport

namespace OAI

/-! # Integer leaf cliques, allowing invalid holes of zero weight -/

namespace ContingencyTables.IntegerWeightedTransport

open scoped BigOperators Classical
open SignedTransport

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The leaf-clique estimate for raw masses. Invalid removals may have
zero mass; no artificial positive weight is assigned to those vertices. -/
theorem raw_leaf_transport (m h H : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hbalance : ∑ i, m i * h i = 0) :
    (∑ i, m i * h i * H i) ^ 2 ≤
      (∑ i, m i * h i ^ 2) * cliqueEnergy m (fun _ => 1) H := by
  cases isEmpty_or_nonempty I with
  | inl he => simp [cliqueEnergy]
  | inr hn =>
    obtain ⟨hub, _, hhub⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
    have hdemand : (∑ i, m i * h i * (H i-H hub)) = ∑ i, m i * h i * H i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hbalance,
        zero_mul, sub_zero]
    have hcs : (∑ i, m i * h i * (H i-H hub)) ^ 2 ≤
        (∑ i, m i * h i ^ 2) * ∑ i, m i * (H i-H hub) ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · intro i _
        exact mul_nonneg (hm i) (sq_nonneg _)
      · intro i _
        exact mul_nonneg (hm i) (sq_nonneg _)
      · intro i _
        exact le_of_eq (by ring)
    have hstar : (∑ i, m i * (H i-H hub) ^ 2) ≤ cliqueEnergy m (fun _ => 1) H := by
      have hs := star_energy_le
        (fun i j => min (m i) (m j) * (H i-H j)^2)
        (fun i j => mul_nonneg (le_min (hm i) (hm j)) (sq_nonneg _))
        (by intro i j; rw [min_comm]; ring) (by intro i; simp) hub
      simp_rw [min_eq_left (hhub _ (Finset.mem_univ _))] at hs
      simpa only [cliqueEnergy, one_mul] using hs
    rw [hdemand] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hstar
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (sq_nonneg _))))

/-- Instantiation at the actual one-removal weights of an integer display. -/
theorem integer_leaf_transport (F : (I → ℕ) → ℝ) (z : I → ℕ)
    (h H : I → ℝ) (hF : ∀ p, 0 ≤ F p)
    (hbalance : ∑ i, oneHole F z i * h i = 0) :
    (∑ i, oneHole F z i * h i * H i)^2 ≤
      holePotential F z h * cliqueEnergy (oneHole F z) (fun _ => 1) H := by
  exact raw_leaf_transport (oneHole F z) h H
    (fun i => by unfold oneHole; split_ifs; exact hF _; exact le_rfl) hbalance

end ContingencyTables.IntegerWeightedTransport

end OAI


