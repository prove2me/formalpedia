-- Prove2me | Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T11:34:18.094517+00:00
-- url     : https://prove2.me/theorems/1d96cd3b-3783-5f8e-8060-0f0a88da9c1c
-- title:
--   Theta Member Of Unitary Monomial Uniformisation Statement
-- statement:
--   Definitions and structural lemmas for Theta Member Of Unitary Monomial Uniformisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberOfUnitaryMonomialUniformisationStatement.lean

import Mathlib
import Definitions.hex_e5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisation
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


