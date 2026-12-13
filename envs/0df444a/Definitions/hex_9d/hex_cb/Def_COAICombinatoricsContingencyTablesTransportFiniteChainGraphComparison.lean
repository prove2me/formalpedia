-- Prove2me | Definitions.hex_9d.hex_cb.Def_COAICombinatoricsContingencyTablesTransportFiniteChainGraphComparison
-- name    : COAICombinatoricsContingencyTablesTransportFiniteChainGraphComparison
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:41:01.604417+00:00
-- url     : https://prove2.me/theorems/9dcbba1c-e081-50bb-a782-90716c2baf57
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportFiniteChainGraphComparison
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_99.hex_04.Def_COAICombinatoricsContingencyTablesTransportFiniteChainWeightVariance

namespace OAI

/-! # Normalize a weighted graph inequality for its reversible chain -/

namespace ContingencyTables.FiniteExposureVariance

open scoped BigOperators
open CommonBasesFPRAS

variable {X : Type*} [Fintype X] [Nonempty X]

lemma chain_poincare_of_weighted_graph (C : FiniteChain X) (w H : X → ℝ)
    (hw : ∀ x,0 < w x) (hπ : ∀ x,C.π x=w x/(∑ y,w y))
    (E K β : ℝ) (hK : 0 ≤ K) (hβ : 0 < β)
    (hv : variance w H ≤ K*E)
    (he : β/(2*(∑ x,w x))*E ≤ C.energy H) :
    C.variance H ≤ (2*K/β)*C.energy H := by
  have hZ : 0 < ∑ x,w x := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
  rw [chain_variance_eq C w H hπ]
  calc
    _ ≤ K*E/(∑ x,w x) := div_le_div_of_nonneg_right hv (le_of_lt hZ)
    _ = (2*K/β)*(β/(2*(∑ x,w x))*E) := by
      field_simp [ne_of_gt hβ,ne_of_gt hZ]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end ContingencyTables.FiniteExposureVariance

end OAI


