-- Prove2me | Definitions.hex_16.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMoveArgumentsLastRowVertex
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMoveArgumentsLastRowVertex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:24:06.17949+00:00
-- url     : https://prove2.me/theorems/16e62323-480d-54ac-93bc-89424f170386
-- title:
--   Flat Tensor Move Arguments Last Row Vertex
-- statement:
--   Definitions and structural lemmas for Flat Tensor Move Arguments Last Row Vertex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatTensorMoveArgumentsLastRowVertex.lean

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnfSupportOfNeOne
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepLeftChangeMeasurePreservingStatement
import Definitions.hex_a4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowVertexAdjacentStepsTranslateFramesStatement
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingFilledArgsMoveInnerLastColumnVertexStatement
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentInnerStepsInvariantStatement
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DownwardVertexMapLastVertexMulOfFrameStatement
import Definitions.hex_18.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseLastInnerVertexInvariantStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
namespace GlobalTheory.TopLevelInv.FlatStep
open GlobalTheory.FunObj.FiniteSupport
section Helpers
variable {k : Type} [Field k]
abbrev StepFam (Γ : Grid k) [MeasurableSpace k] : Type :=
  ∀ i : Fin (Γ.m - 1), (StepVar (Fin (topRank Γ (i + 1))) (Γ.m - 2 - i) (Fin (topRank Γ i)) → k) ≃ᵐ
    (StepVar (Fin (topRank Γ (i + 1))) (Γ.m - 2 - i) (Fin (topRank Γ i)) → k)
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
end Helpers
end GlobalTheory.TopLevelInv.FlatStep


