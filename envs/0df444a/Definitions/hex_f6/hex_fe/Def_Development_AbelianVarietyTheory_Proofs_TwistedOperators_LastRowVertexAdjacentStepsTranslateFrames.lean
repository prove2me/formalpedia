-- Prove2me | Definitions.hex_f6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowVertexAdjacentStepsTranslateFrames
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowVertexAdjacentStepsTranslateFrames
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:11:20.563911+00:00
-- url     : https://prove2.me/theorems/f6fe2913-af63-5513-b168-62a9ea09d026
-- title:
--   Last Row Vertex Adjacent Steps Translate Frames
-- statement:
--   Definitions and structural lemmas for Last Row Vertex Adjacent Steps Translate Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowVertexAdjacentStepsTranslateFrames.lean

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnfSupportOfNeOne
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepLeftChangeMeasurePreservingStatement
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepPointMulPeriodUnipotentGLMeasurePreservingStatement
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentStepsInvariantVertexStatement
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
open GlobalTheory.FunObj.FiniteSupport
namespace GlobalTheory.FlatStepVertex
end GlobalTheory.FlatStepVertex


