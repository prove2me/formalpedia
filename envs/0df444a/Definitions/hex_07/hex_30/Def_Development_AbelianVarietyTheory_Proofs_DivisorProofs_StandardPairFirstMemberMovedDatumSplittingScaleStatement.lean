-- Prove2me | Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberMovedDatumSplittingScaleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberMovedDatumSplittingScaleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:48.474515+00:00
-- url     : https://prove2.me/theorems/0730d612-ed02-59bc-b7fe-2c68e749e2f8
-- title:
--   Standard Pair First Member Moved Datum Splitting Scale Statement
-- statement:
--   Definitions and structural lemmas for Standard Pair First Member Moved Datum Splitting Scale Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFirstMemberMovedDatumSplittingScaleStatement.lean

import Mathlib
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberMovedDatumSplittingScale
import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


