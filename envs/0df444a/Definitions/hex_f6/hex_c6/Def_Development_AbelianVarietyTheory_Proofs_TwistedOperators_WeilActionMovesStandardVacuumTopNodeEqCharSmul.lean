-- Prove2me | Definitions.hex_f6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionMovesStandardVacuumTopNodeEqCharSmul
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionMovesStandardVacuumTopNodeEqCharSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:02.741933+00:00
-- url     : https://prove2.me/theorems/f6c60075-a4a9-5c9b-875f-d1c1ce7a0cec
-- title:
--   Weil Action Moves Standard Vacuum Top Node Eq Char Smul
-- statement:
--   Definitions and structural lemmas for Weil Action Moves Standard Vacuum Top Node Eq Char Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionMovesStandardVacuumTopNodeEqCharSmul.lean

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_70.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacePartFixesStandardVacuumStatement
import Definitions.hex_a7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIdeleModulusConjLevelDetEqOneStatement
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTupleHeckeCharacterDetIdeleEqProdLocalStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
namespace GlobalTheory.TopLevelInv
end GlobalTheory.TopLevelInv
end


