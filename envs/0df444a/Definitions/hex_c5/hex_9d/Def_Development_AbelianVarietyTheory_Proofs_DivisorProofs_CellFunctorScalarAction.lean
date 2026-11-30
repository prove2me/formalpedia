-- Prove2me | Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:53.22731+00:00
-- url     : https://prove2.me/theorems/c59d5b7b-044d-50f1-881f-5686ed76eccc
-- title:
--   Cell Functor Scalar Action
-- statement:
--   Definitions and structural lemmas for Cell Functor Scalar Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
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
namespace GlobalTheory.CellLowerScalar
open GlobalTheory.SplitWeil
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end GlobalTheory.CellLowerScalar


