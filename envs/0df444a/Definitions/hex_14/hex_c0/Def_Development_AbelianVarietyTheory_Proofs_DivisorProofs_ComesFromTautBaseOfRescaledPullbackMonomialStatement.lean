-- Prove2me | Definitions.hex_14.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromTautBaseOfRescaledPullbackMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromTautBaseOfRescaledPullbackMonomialStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:19:02.675045+00:00
-- url     : https://prove2.me/theorems/14c09fa9-cc3a-561c-ae55-afa290023e02
-- title:
--   Comes From Taut Base Of Rescaled Pullback Monomial Statement
-- statement:
--   Definitions and structural lemmas for Comes From Taut Base Of Rescaled Pullback Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComesFromTautBaseOfRescaledPullbackMonomialStatement.lean

import Mathlib
import Definitions.hex_7f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromTautBaseOfRescaledPullbackMonomial
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


