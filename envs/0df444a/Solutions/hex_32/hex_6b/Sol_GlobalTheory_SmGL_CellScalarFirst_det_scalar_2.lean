-- Prove2me | solution 2 for GlobalTheory.SmGL.CellScalarFirst.det_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:48.041631+00:00
-- url     : https://prove2.me/submissions/c14077aa-83d2-4455-8c5b-791a715f3a73

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CellScalarFirst
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (n : ℕ) (z : kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) z) = z ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
