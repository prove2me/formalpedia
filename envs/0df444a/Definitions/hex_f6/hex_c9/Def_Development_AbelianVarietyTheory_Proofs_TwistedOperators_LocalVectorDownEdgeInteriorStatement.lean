-- Prove2me | Definitions.hex_f6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorDownEdgeInteriorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorDownEdgeInteriorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:10:40.428347+00:00
-- url     : https://prove2.me/theorems/f6c97982-8108-5235-980c-612c1d4a41bd
-- title:
--   Local Vector Down Edge Interior Statement
-- statement:
--   Definitions and structural lemmas for Local Vector Down Edge Interior Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalVectorDownEdgeInteriorStatement.lean

import Mathlib
import Definitions.hex_19.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorDownEdgeInterior
import Mathlib
import Definitions.hex_93.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorGiven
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


