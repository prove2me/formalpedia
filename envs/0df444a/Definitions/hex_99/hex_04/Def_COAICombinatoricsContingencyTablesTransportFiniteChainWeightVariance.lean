-- Prove2me | Definitions.hex_99.hex_04.Def_COAICombinatoricsContingencyTablesTransportFiniteChainWeightVariance
-- name    : COAICombinatoricsContingencyTablesTransportFiniteChainWeightVariance
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:40:09.88828+00:00
-- url     : https://prove2.me/theorems/99042f1b-7d2d-5777-aac5-528cabbdcc55
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportFiniteChainWeightVariance
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_80.hex_44.Def_COAICombinatoricsContingencyTablesTransportFiniteExposureVariance

namespace OAI

/-! # Normalizing a finite weighted variance -/

namespace ContingencyTables.FiniteExposureVariance

open scoped BigOperators
open CommonBasesFPRAS

variable {X : Type*} [Fintype X]

lemma chain_variance_eq (C : FiniteChain X) (w H : X → ℝ)
    (hπ : ∀ x,C.π x=w x/(∑ y,w y)) :
    C.variance H=variance w H/(∑ x,w x) := by
  have hm : C.mean H=mean w H := by
    unfold FiniteChain.mean mean
    simp_rw [hπ,div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  unfold FiniteChain.variance FiniteChain.inner variance
  rw [hm]
  simp_rw [hπ]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

end ContingencyTables.FiniteExposureVariance

end OAI


