-- Prove2me | Definitions.hex_f6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatingConstantMemTraitFractionFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatingConstantMemTraitFractionFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:29.28448+00:00
-- url     : https://prove2.me/theorems/f6cd9da7-21d2-5f7d-aeb6-5ccbf3a03807
-- title:
--   Relating Constant Mem Trait Fraction Field Statement
-- statement:
--   Definitions and structural lemmas for Relating Constant Mem Trait Fraction Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelatingConstantMemTraitFractionFieldStatement.lean

import Mathlib
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatingConstantMemTraitFractionField
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


