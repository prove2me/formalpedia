-- Prove2me | Definitions.hex_81.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationsCharacterIsoAssociatedCoordStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationsCharacterIsoAssociatedCoordStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:37:31.31813+00:00
-- url     : https://prove2.me/theorems/81eb9e46-029b-5f45-81cd-c0224e1d1612
-- title:
--   Linear Uniformisations Character Iso Associated Coord Statement
-- statement:
--   Definitions and structural lemmas for Linear Uniformisations Character Iso Associated Coord Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearUniformisationsCharacterIsoAssociatedCoordStatement.lean

import Mathlib
import Definitions.hex_32.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationsCharacterIsoAssociatedCoord
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc Formalism.L2.Pj
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory


