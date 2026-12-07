-- Prove2me | Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:43.258096+00:00
-- url     : https://prove2.me/theorems/250af32b-4f3c-5dac-8993-f8b41c59aee2
-- title:
--   Eventually Cofinite Under Of Eventually Cofinite Place Statement
-- statement:
--   Definitions and structural lemmas for Eventually Cofinite Under Of Eventually Cofinite Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement.lean

import Mathlib
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlace
import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL


