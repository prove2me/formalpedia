-- Prove2me | Definitions.hex_5c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionFramedPointsIsActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionFramedPointsIsActionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:13:40.457476+00:00
-- url     : https://prove2.me/theorems/5c2f6f2c-2558-5a43-b81b-5415d13c5d71
-- title:
--   Level Action Framed Points Is Action Statement
-- statement:
--   Definitions and structural lemmas for Level Action Framed Points Is Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionFramedPointsIsActionStatement.lean

import Mathlib
import Definitions.hex_6c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionFramedPointsIsAction
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


