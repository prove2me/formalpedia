-- Prove2me | Definitions.hex_80.hex_4e.Def_COAICombinatoricsContingencyTablesTransportIntegerTransportCoefficient
-- name    : COAICombinatoricsContingencyTablesTransportIntegerTransportCoefficient
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:31:23.021797+00:00
-- url     : https://prove2.me/theorems/804e26d2-0281-5e36-8c00-05e25fc345a8
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportIntegerTransportCoefficient
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_df.hex_2b.Def_COAICombinatoricsContingencyTablesTransportIntegerRootTransport

namespace OAI

/-! # Eliminating the actual auxiliary-defect coefficient

Conditional repair bounds each auxiliary defect fibre by one endpoint
child. The elementary reciprocal calculation below converts their sum
into the manuscript's uniform adjacent-mean transport constant.
-/

namespace ContingencyTables.IntegerWeightedTransport

lemma root_coefficient_bound (s t K c d : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hK : 0 ≤ K) (hc : c ≤ d*max s t) :
    min s t*(1/s+1/t+K*c/(s*t)) ≤ 2+K*d := by
  wlog hst : s ≤ t generalizing s t
  · have h := this t s ht hs (by simpa only [max_comm] using hc) (le_of_not_ge hst)
    simpa only [min_comm,mul_comm t s,add_comm (1/t) (1/s)] using h
  rw [min_eq_left hst,max_eq_right hst] at *
  have he : s*(1/s+1/t+K*c/(s*t))=1+s/t+K*(c/t) := by
    field_simp
  rw [he]
  have hst' : s/t ≤ 1 := (div_le_one ht).mpr hst
  have hc' : c/t ≤ d := (div_le_iff₀ ht).mpr hc
  have hkc := mul_le_mul_of_nonneg_left hc' hK
  linarith

/-- The hard root transport and the proved repair domination give the
uniform adjacent-mean estimate used in exposure variance. -/
theorem repaired_root_transport (s t c d W E Δ : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hE : 0 ≤ E)
    (hc : c ≤ d*max s t)
    (htransport : Δ^2 ≤ (1/s+1/t+2*(W+1)^2*c/(s*t))*E) :
    min s t*Δ^2 ≤ (2+2*d*(W+1)^2)*E := by
  have hcoef := root_coefficient_bound s t (2*(W+1)^2) c d hs ht (by positivity) hc
  calc
    _ ≤ min s t*((1/s+1/t+2*(W+1)^2*c/(s*t))*E) :=
      mul_le_mul_of_nonneg_left htransport (le_min hs.le ht.le)
    _ = (min s t*(1/s+1/t+2*(W+1)^2*c/(s*t)))*E := by ring
    _ ≤ (2+(2*(W+1)^2)*d)*E := mul_le_mul_of_nonneg_right hcoef hE
    _ = _ := by ring

end ContingencyTables.IntegerWeightedTransport

end OAI


