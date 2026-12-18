-- Prove2me | Definitions.hex_ab.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUniformisationGenericFibreIsPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUniformisationGenericFibreIsPullbackStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:55:13.49503+00:00
-- url     : https://prove2.me/theorems/ab4542fe-cc0c-5908-82b8-1095949b9b1a
-- title:
--   Unitary Uniformisation Generic Fibre Is Pullback Statement
-- statement:
--   Definitions and structural lemmas for Unitary Uniformisation Generic Fibre Is Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryUniformisationGenericFibreIsPullbackStatement.lean

import Mathlib
import Definitions.hex_38.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUniformisationGenericFibreIsPullback
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep


