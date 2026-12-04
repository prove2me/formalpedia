-- Prove2me | Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TermDatumRowMoveLevelEdgeFactors
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TermDatumRowMoveLevelEdgeFactors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T19:22:05.622822+00:00
-- url     : https://prove2.me/theorems/880f1f7d-5c27-5cf5-bc4b-cfaf7c599ce0
-- title:
--   Term Datum Row Move Level Edge Factors
-- statement:
--   Definitions and structural lemmas for Term Datum Row Move Level Edge Factors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TermDatumRowMoveLevelEdgeFactors.lean

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedLocalTotalTensorFixedByInnerVertexLevelStatement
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.FlatRowMove
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.FlatRowMove


