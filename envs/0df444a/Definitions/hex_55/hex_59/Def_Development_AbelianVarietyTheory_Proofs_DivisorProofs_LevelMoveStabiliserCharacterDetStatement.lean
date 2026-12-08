-- Prove2me | Definitions.hex_55.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveStabiliserCharacterDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveStabiliserCharacterDetStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:24:03.867887+00:00
-- url     : https://prove2.me/theorems/555920db-1c61-5785-93a6-f78a651b5846
-- title:
--   Level Move Stabiliser Character Det Statement
-- statement:
--   Definitions and structural lemmas for Level Move Stabiliser Character Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMoveStabiliserCharacterDetStatement.lean

import Mathlib
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveStabiliserCharacterDet
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


