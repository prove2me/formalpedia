-- Prove2me | solution 2 for GlobalTheory.CellFirstDet.cellFunctor_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:37.196592+00:00
-- url     : https://prove2.me/submissions/dd5feaf0-88e6-4a44-89b3-5f9068ea2829

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellFirstDet
open DetProdCells
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
theorem solution (F : CellSp χ₁ χ₂ u v) (x y : Levi k (Two (Fin 1) (Fin (u + v)))) :
    (cellFunctor (what₂ u v) (cols u v) (detPair χ₁ χ₂ u v) x F).1.1 y = F.1.1 (y * x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
