-- Prove2me | Definitions.hex_bb.hex_54.Def_COAICombinatoricsContingencyTablesTransportContextWeightedEnumeration
-- name    : COAICombinatoricsContingencyTablesTransportContextWeightedEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:40:55.311295+00:00
-- url     : https://prove2.me/theorems/bb548bb6-3eb7-5597-b2e2-878fb2a79ba0
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportContextWeightedEnumeration
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_06.hex_bc.Def_COAICombinatoricsContingencyTablesSamplingSmallContextEnumeration
import Definitions.hex_31.hex_03.Def_COAICombinatoricsContingencyTablesTransportExcessContextProfiles

namespace OAI

/-! # Physical observables in the literal conditional enumeration -/

namespace ContingencyTables.SmallContextEnumeration

open scoped BigOperators Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres
open LargePairEnumeration BalancedEnumeration BalancedFamily
open FirstPaperContextTransport FirstPaperPhysicalMarginal ExcessContextProfiles
open IntegerWeightedTransport

universe u

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- Arbitrary physical observables keep exactly the same completion
multiplicity in recursive elimination and in the literal child fibre. -/
theorem eliminate_context_eq_weighted_sum (small : I → J → Bool) (B : I → J → ℕ)
    (s : I×J) (hs : small s.1 s.2=true) (σ : I×J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U)
    (hσ : ∀ a : Earlier small s,σ a.val.val ≤ U) (k : Fin (U+1))
    {n : ℕ} (e : Fin n ≃ Later small s) (F : SmallProfile small → ℝ) :
    eliminate (widths (fun _ : Fin n => U))
      (fun p => F (assemble small s hs σ U e p)) (childProfile U k.val)=
      ∑ z : BalancedProfiles small B s σ k.val,F (naturalProfile z.val) := by
  rw [eliminate_eq_sum]
  apply Fintype.sum_equiv (((assignmentEquiv (fun _ : Fin n => U)).trans
    (reindexChoices small s e)).trans (balancedContextEquiv small B s hs σ U hB hσ k))
  intro q
  unfold assemble
  rw [physical_embedding_eq small B s hs σ U hB hσ k e q]
  rfl

end ContingencyTables.SmallContextEnumeration

end OAI


