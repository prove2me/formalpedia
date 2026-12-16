-- Prove2me | Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdExpansionFunctionsRowVertexInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdExpansionFunctionsRowVertexInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:43.067307+00:00
-- url     : https://prove2.me/theorems/ad957c78-ad7a-5243-8261-d923ff9ecf29
-- title:
--   Sum Prod Expansion Functions Row Vertex Invariant Statement
-- statement:
--   Definitions and structural lemmas for Sum Prod Expansion Functions Row Vertex Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProdExpansionFunctionsRowVertexInvariantStatement.lean

import Mathlib
import Definitions.hex_fc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdExpansionFunctionsRowVertexInvariant
import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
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


