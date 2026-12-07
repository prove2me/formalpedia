-- Prove2me | Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormAtEachLocationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormAtEachLocationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:48.630086+00:00
-- url     : https://prove2.me/theorems/0ee635fc-e34c-5917-9d0c-55ecf67ca880
-- title:
--   Form At Each Location Statement
-- statement:
--   Definitions and structural lemmas for Form At Each Location Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormAtEachLocationStatement.lean

import Mathlib
import Definitions.hex_a7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormAtEachLocation
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


