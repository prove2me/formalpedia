-- Prove2me | solution 3 for GlobalTheory.SmGL.CellScalarFirst.det_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:15:12.869104+00:00
-- url     : https://prove2.me/submissions/7d5ff411-4958-4d41-b2b7-edc94cdd3c9d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold GeneralLinearGroup.det; try unfold GeneralLinearGroup.scalar; first | rfl | omega | ring | norm_num | simp_all | grind)
