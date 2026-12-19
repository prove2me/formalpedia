-- Prove2me | Definitions.hex_91.hex_82.Def_CVQKD_TraceClass_FiniteTensor
-- name    : CVQKD_TraceClass_FiniteTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:24.564711+00:00
-- url     : https://prove2.me/theorems/9182d788-a787-5c0c-ab18-dc15cf9ace86
-- title:
--   CVQKD definitions for TraceClass / FiniteTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.FiniteTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `finiteProduct`, `finiteProduct_apply`, `finiteProduct_basis` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.FiniteTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/FiniteTensor.lean#L11-L59

import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators TensorProduct ComplexConjugate
namespace CVQKD.TraceClass
variable {I F : Type*} [Fintype I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def finiteProduct (x : EuclideanSpace ℂ I) (f : F) : Blocks I F :=
  WithLp.toLp 2 (fun i => x i • f)

omit [Fintype I] [CompleteSpace F] in
@[simp] theorem finiteProduct_apply (x : EuclideanSpace ℂ I) (f : F) (i : I) :
    finiteProduct x f i = x i • f := rfl

theorem finiteProduct_basis (i : I) (f : F) :
    finiteProduct (EuclideanSpace.basisFun I ℂ i) f = insert i f := by
  classical
  ext j
  simp [EuclideanSpace.basisFun_apply, insert_apply, eq_comm]

end CVQKD.TraceClass


