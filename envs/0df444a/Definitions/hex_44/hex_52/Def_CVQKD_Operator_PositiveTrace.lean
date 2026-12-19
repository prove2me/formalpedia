-- Prove2me | Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
-- name    : CVQKD_Operator_PositiveTrace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:07.92441+00:00
-- url     : https://prove2.me/theorems/4452fafa-f017-52b5-82c4-37c80cca5f70
-- title:
--   CVQKD definitions for Operator / PositiveTrace
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.PositiveTrace` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `finite_orthonormal_diagonal_le_trace`, `orthonormal_finset_diagonal_le_trace`, `orthonormal_tsum_diagonal_le_trace`, `positiveOperatorTrace`, `positiveOperatorTrace_le` (5 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.PositiveTrace` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/PositiveTrace.lean#L11-L42

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
open scoped BigOperators ENNReal
namespace CVQKD.Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The standard extended positive trace, defined without choosing a Hilbert basis.
For positive operators it is the supremum of all finite orthonormal diagonal sums. -/
def positiveOperatorTrace (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (v : Fin m → H) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re

theorem finite_orthonormal_diagonal_le_trace (T : H →L[ℂ] H) {m : ℕ}
    (v : Fin m → H) (hv : Orthonormal ℂ v) :
    (∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T :=
  le_iSup_of_le m (le_iSup_of_le v (le_iSup_of_le hv le_rfl))

theorem positiveOperatorTrace_le {T : H →L[ℂ] H} {c : ℝ≥0∞}
    (h : ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℂ v →
      (∑ i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ c) :
    positiveOperatorTrace T ≤ c := by
  exact iSup_le fun m => iSup_le fun v => iSup_le fun hv => h m v hv

theorem orthonormal_finset_diagonal_le_trace {ι : Type*}
    (T : H →L[ℂ] H) (v : ι → H) (hv : Orthonormal ℂ v) (s : Finset ι) :
    (∑ i ∈ s, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T := by
  classical
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hw : Orthonormal ℂ (fun i => v (e i)) :=
    hv.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have h := finite_orthonormal_diagonal_le_trace T (fun i => v (e i)) hw
  convert h using 1
  rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]

theorem orthonormal_tsum_diagonal_le_trace {ι : Type*}
    (T : H →L[ℂ] H) (v : ι → H) (hv : Orthonormal ℂ v) :
    (∑' i, ENNReal.ofReal (inner ℂ (v i) (T (v i))).re) ≤ positiveOperatorTrace T := by
  exact ENNReal.summable.tsum_le_of_sum_le fun s => orthonormal_finset_diagonal_le_trace T v hv s

end CVQKD.Operator


