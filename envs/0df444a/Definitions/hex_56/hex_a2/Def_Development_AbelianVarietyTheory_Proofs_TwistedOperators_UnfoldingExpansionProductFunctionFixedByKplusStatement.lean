-- Prove2me | Definitions.hex_56.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:59:00.936554+00:00
-- url     : https://prove2.me/theorems/56a25c9d-c9b4-5cd6-9b6f-6da1a4d472d7
-- title:
--   Unfolding Expansion Product Function Fixed By Kplus Statement
-- statement:
--   Definitions and structural lemmas for Unfolding Expansion Product Function Fixed By Kplus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingExpansionProductFunctionFixedByKplusStatement.lean

import Mathlib
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplus
import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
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


