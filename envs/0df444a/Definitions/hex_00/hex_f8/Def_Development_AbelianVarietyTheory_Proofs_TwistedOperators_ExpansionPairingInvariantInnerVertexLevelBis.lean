-- Prove2me | Definitions.hex_00.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevelBis
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevelBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:55:49.084352+00:00
-- url     : https://prove2.me/theorems/00f8d5a9-1205-520c-b1d4-85d483ba6b4c
-- title:
--   Expansion Pairing Invariant Inner Vertex Level Bis
-- statement:
--   Definitions and structural lemmas for Expansion Pairing Invariant Inner Vertex Level Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionPairingInvariantInnerVertexLevelBis.lean

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_10.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteReproducingOfSubmodule
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecMemThetaSub
import Definitions.hex_54.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairFnUpdateLinear
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairFnUpdateMoveV
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionTensorSumInvariantGridRowLevelStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.RowVertexInv
end GlobalTheory.RowVertexInv


