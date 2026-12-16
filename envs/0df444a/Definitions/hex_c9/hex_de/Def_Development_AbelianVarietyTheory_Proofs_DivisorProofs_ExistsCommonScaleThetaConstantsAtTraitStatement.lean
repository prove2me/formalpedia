-- Prove2me | Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTraitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:13:09.223126+00:00
-- url     : https://prove2.me/theorems/c9de94ff-4d88-57a4-a0a5-9ecaa76856b9
-- title:
--   Exists Common Scale Theta Constants At Trait Statement
-- statement:
--   Definitions and structural lemmas for Exists Common Scale Theta Constants At Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonScaleThetaConstantsAtTraitStatement.lean

import Mathlib
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTrait
import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


