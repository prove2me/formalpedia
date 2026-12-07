-- Prove2me | Definitions.hex_2b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalArtinCompNormCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalArtinCompNormCompatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:30:00.853406+00:00
-- url     : https://prove2.me/theorems/2bba2e4c-60bb-5671-a73f-9d908c26af9a
-- title:
--   Local Artin Comp Norm Compat Statement
-- statement:
--   Definitions and structural lemmas for Local Artin Comp Norm Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalArtinCompNormCompatStatement.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalArtinCompNormCompat
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


