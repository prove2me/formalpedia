-- Prove2me | Definitions.hex_ef.hex_da.Def_COAICombinatoricsContingencyTablesTransportFiniteExposureBudget
-- name    : COAICombinatoricsContingencyTablesTransportFiniteExposureBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:53:18.545155+00:00
-- url     : https://prove2.me/theorems/efdab998-c23d-5470-92ee-db534a51b44f
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportFiniteExposureBudget
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_78.hex_8a.Def_COAICombinatoricsContingencyTablesTransportFinitePrefixVariance

namespace OAI

/-! # The finite exposure depth and polynomial coefficient -/

namespace ContingencyTables.FiniteExposureVariance

open scoped Classical

theorem variance_le_polynomial_budget {A : Type*} [Fintype A] {q : ℕ}
    (w H : (Fin q → A) → ℝ) (hw : ∀ a,0 ≤ w a) (d U : ℕ) (hq : q ≤ d)
    (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ k : Fin q,prefixContribution w H k ≤ 4*d*((U:ℝ)+1)^6*E) :
    variance w H ≤ 4*(d:ℝ)^2*((U:ℝ)+1)^6*E := by
  have hv := variance_le_prefix_budget w H hw (4*d*((U:ℝ)+1)^6*E) hb
  have hq' : (q:ℝ) ≤ d := by exact_mod_cast hq
  have hcoef : 0 ≤ 4*(d:ℝ)*((U:ℝ)+1)^6 := by positivity
  calc
    _ ≤ q*(4*d*((U:ℝ)+1)^6*E) := hv
    _ ≤ (d:ℝ)*(4*d*((U:ℝ)+1)^6*E) := mul_le_mul_of_nonneg_right hq' (mul_nonneg hcoef hE)
    _ = _ := by ring

end ContingencyTables.FiniteExposureVariance

end OAI


