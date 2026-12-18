-- Prove2me | Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjectiveStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:14:43.711319+00:00
-- url     : https://prove2.me/theorems/5bf8acea-e7d0-59ef-87bf-1c8507b9e8e2
-- title:
--   Exists Unitary Uniformisation Base Change Injective Statement
-- statement:
--   Definitions and structural lemmas for Exists Unitary Uniformisation Base Change Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryUniformisationBaseChangeInjectiveStatement.lean

import Mathlib
import Definitions.hex_1c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjective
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


