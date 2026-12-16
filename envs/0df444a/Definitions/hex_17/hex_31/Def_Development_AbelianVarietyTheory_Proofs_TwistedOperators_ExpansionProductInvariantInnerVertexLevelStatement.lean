-- Prove2me | Definitions.hex_17.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionProductInvariantInnerVertexLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionProductInvariantInnerVertexLevelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:18.784027+00:00
-- url     : https://prove2.me/theorems/1731a4ae-6c69-51fe-8284-44a87ad42c76
-- title:
--   Expansion Product Invariant Inner Vertex Level Statement
-- statement:
--   Definitions and structural lemmas for Expansion Product Invariant Inner Vertex Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExpansionProductInvariantInnerVertexLevelStatement.lean

import Mathlib
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionProductInvariantInnerVertexLevel
import Mathlib
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColMapEqColMapV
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


