-- Prove2me | Definitions.hex_4f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharNormDescentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharNormDescentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:00.613576+00:00
-- url     : https://prove2.me/theorems/4f04260d-f0d5-5654-a30e-ecb26315678e
-- title:
--   Hecke Char Norm Descent Statement
-- statement:
--   Definitions and structural lemmas for Hecke Char Norm Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharNormDescentStatement.lean

import Mathlib
import Definitions.hex_4d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharNormDescent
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


