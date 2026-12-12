-- Prove2me | Definitions.hex_e4.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantParabolicBasePoint
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantParabolicBasePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:47.16781+00:00
-- url     : https://prove2.me/theorems/e4a69e9b-b607-5727-976a-586d4acda2ac
-- title:
--   Expansion Pairing Invariant Parabolic Base Point
-- statement:
--   Definitions and structural lemmas for Expansion Pairing Invariant Parabolic Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionPairingInvariantParabolicBasePoint.lean

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
import Definitions.hex_54.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCompMulFin
import Definitions.hex_c9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairVecSumEqOfProdEq
import Definitions.hex_56.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplusStatement
import Definitions.hex_69.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecIsThetaFunO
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.TopZeroInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.TopZeroInv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
end GlobalTheory.TopZeroInv


