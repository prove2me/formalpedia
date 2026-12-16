-- Prove2me | Definitions.hex_70.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionPairingInvariantInnerVertexLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:03.6215+00:00
-- url     : https://prove2.me/theorems/70e6131b-441a-5e21-9539-ba2dce9996d1
-- title:
--   Expansion Pairing Invariant Inner Vertex Level
-- statement:
--   Definitions and structural lemmas for Expansion Pairing Invariant Inner Vertex Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionPairingInvariantInnerVertexLevel.lean

import Mathlib
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColMapEqColMapV
import Definitions.hex_83.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCompTranslate
import Definitions.hex_c3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecIsThetaFunOAlt
import Definitions.hex_e4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairVEqOfProdFunEq
import Definitions.hex_17.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionProductInvariantInnerVertexLevelStatement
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.ExpansionInvariance
end GlobalTheory.ExpansionInvariance
end


