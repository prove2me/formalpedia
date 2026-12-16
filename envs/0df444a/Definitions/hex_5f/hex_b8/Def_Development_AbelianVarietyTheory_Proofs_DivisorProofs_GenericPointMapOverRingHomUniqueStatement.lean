-- Prove2me | Definitions.hex_5f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMapOverRingHomUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMapOverRingHomUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:06:30.117332+00:00
-- url     : https://prove2.me/theorems/5fb897b8-e82f-5546-98cb-1116816522cd
-- title:
--   Generic Point Map Over Ring Hom Unique Statement
-- statement:
--   Definitions and structural lemmas for Generic Point Map Over Ring Hom Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointMapOverRingHomUniqueStatement.lean

import Mathlib
import Definitions.hex_23.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMapOverRingHomUnique
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj


