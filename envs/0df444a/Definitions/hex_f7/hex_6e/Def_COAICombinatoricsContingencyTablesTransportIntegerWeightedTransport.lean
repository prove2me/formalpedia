-- Prove2me | Definitions.hex_f7.hex_6e.Def_COAICombinatoricsContingencyTablesTransportIntegerWeightedTransport
-- name    : COAICombinatoricsContingencyTablesTransportIntegerWeightedTransport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:03:48.381469+00:00
-- url     : https://prove2.me/theorems/f76e5953-bb09-5b6f-8c64-9c3e83f64c74
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportIntegerWeightedTransport
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_e2.hex_87.Def_COAICombinatoricsContingencyTablesTransportIntegerMarginal

namespace OAI

/-!
# The actual weighted integer pair estimate

For first-paper transport the pair display has total B+1 and capacity B,
so only the interior matrices are valid. The potential identity uses
exactly those matrices and the actual cumulative cross entries; it never
assumes an endpoint matrix signature.
-/

namespace ContingencyTables.IntegerWeightedTransport

open scoped BigOperators Classical Matrix
open CommonBasesFPRAS FactorialSignatures IntegerMarginal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The D'=B+1 weighted estimate for the actual raw integer removal forms.
The required balance is the zero total signed cross flow at the pair. -/
theorem weighted_pair_potential
    (F : ((I ⊕ Bool) → ℕ) → ℝ) (M : ℕ) (z : I → ℕ) (v : I → ℝ)
    (hsig : ∀ j, 0 < j → j < M →
      OnePositiveDirection (integerRemovalMatrix F (profile z j (M-j))).toBilin')
    (hpos : ∀ j, 0 < j → j < M → 0 < F (profile z (j-1) (M-1-j)))
    (hbalance : pairCumulative (cross F M z) v M = 0) :
    2*(∑ j ∈ Finset.range (M+1), innerWeight F M z j *
      pairCoefficient (cross F M z) (innerWeight F M z) v j ^ 2) ≤
      -(∑ j ∈ Finset.range (M+1), (j:ℝ)*((M:ℝ)-j)*
        (pairMatrix F M z j).toBilin' (old v) (old v)) := by
  apply balancedPair_weighted_potential M (fun j => (pairMatrix F M z j).toBilin') old
    (Pi.single (.inr false) 1) (Pi.single (.inr true) 1) (cross F M z) (innerWeight F M z) v
  · intro j _ _ x y
    exact (matrix_bilin_symm _ (integerRemoval_symm _ _)).eq x y
  · exact hsig
  · simp [innerWeight]
  · simp [innerWeight]
  · intro j hj0 hjM
    have ht : 0 < j ∧ j < M := ⟨hj0,hjM⟩
    simpa only [innerWeight,if_pos ht] using hpos j hj0 hjM
  · exact hbalance
  · intro j _ hjM; simpa using pairMatrix_aa F M z j hjM.le
  · intro j _ hjM; simpa using pairMatrix_bb F M z j hjM.le
  · intro j _ hjM; simpa using pairMatrix_ab F M z j hjM.le
  · intro j _ hjM; exact cross_a F M z j hjM.le v
  · intro j _ hjM; exact cross_b F M z j hjM.le v

end ContingencyTables.IntegerWeightedTransport

end OAI


