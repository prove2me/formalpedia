-- Prove2me | Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
-- name    : CVQKD_TraceClass_PartialTrace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:41.363813+00:00
-- url     : https://prove2.me/theorems/6426804b-a2cb-556e-8e55-c255ef4ce574
-- title:
--   CVQKD definitions for TraceClass / PartialTrace
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PartialTrace` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `marginal`, `marginal_apply`, `marginal_trace`, `trace_eq_sum_block` (4 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PartialTrace` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PartialTrace.lean#L11-L40

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trace_eq_sum_block (T : TC (Blocks I F)) : trace T = ∑ i, trace (block T i i) := by
  let b := chosenBasis F
  rw [trace_eq_basis (blockBasis b)]
  have hsum := (diagonal_summable (blockBasis b) T.property).tsum_prod
  unfold traceIn
  rw [hsum, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_eq_basis b]
  simp only [traceIn, blockBasis_apply, insert_inner, block_apply]

/-- Trace over the arbitrary Hilbert factor, with the input-first block order. -/
def marginal : TC (Blocks I F) →ₗ[ℂ] Matrix I I ℂ where
  toFun T a b := trace (block T a b)
  map_add' T S := by
    ext a b
    change trace (crossMap (coord a) (coord b) (T + S)) = _
    rw [map_add, map_add]
    rfl
  map_smul' c T := by
    ext a b
    change trace (crossMap (coord a) (coord b) (c • T)) = _
    rw [map_smul, map_smul]
    rfl

@[simp] theorem marginal_apply (T : TC (Blocks I F)) (a b : I) :
    marginal T a b = trace (block T a b) := rfl

theorem marginal_trace (T : TC (Blocks I F)) : (marginal T).trace = trace T :=
  (trace_eq_sum_block T).symm

end CVQKD.TraceClass


