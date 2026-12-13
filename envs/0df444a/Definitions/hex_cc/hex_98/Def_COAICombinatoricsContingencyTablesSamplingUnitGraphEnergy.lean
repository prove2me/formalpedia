-- Prove2me | Definitions.hex_cc.hex_98.Def_COAICombinatoricsContingencyTablesSamplingUnitGraphEnergy
-- name    : COAICombinatoricsContingencyTablesSamplingUnitGraphEnergy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:52:00.315369+00:00
-- url     : https://prove2.me/theorems/cc988dd7-856a-5b64-bc48-80de2c8667bf
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingUnitGraphEnergy
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_39.hex_4b.Def_COAICombinatoricsContingencyTablesTransportMetropolisChain

namespace OAI

/-! # Energy of the unit-weight local-proposal chain -/

namespace ContingencyTables.MetropolisChain

open scoped BigOperators Classical
open CommonBasesFPRAS

noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X]

lemma unit_chain_energy (Adj : X → X → Prop) (hsym : ∀ x y,Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ) (hdegree : ∀ x,(Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D:ℝ)*β ≤ 1/2) (H : X → ℝ) :
    (chain (fun _ => 1) (fun _ => by norm_num) Adj hsym β hβ D hdegree hproposal).energy H=
      (β/(Fintype.card X:ℝ))*((∑ x,∑ y,if Adj x y then (H x-H y)^2 else 0)/2) := by
  unfold chain
  rw [FiniteChain.ofMoves_energy]
  simp only [move,div_self (one_ne_zero : (1:ℝ)≠0),min_self,mul_one,
    normalizer,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hterm (x y : X) :
      (1/(Fintype.card X:ℝ))*(if Adj x y then β else 0)*(H x-H y)^2=
      (β/(Fintype.card X:ℝ))*(if Adj x y then (H x-H y)^2 else 0) := by
    split_ifs <;> ring
  simp_rw [hterm,←Finset.mul_sum]
  ring

end
end ContingencyTables.MetropolisChain

end OAI


