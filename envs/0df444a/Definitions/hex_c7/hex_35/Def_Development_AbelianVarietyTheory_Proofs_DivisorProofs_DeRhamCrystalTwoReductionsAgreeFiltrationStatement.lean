-- Prove2me | Definitions.hex_c7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCrystalTwoReductionsAgreeFiltrationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCrystalTwoReductionsAgreeFiltrationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T02:14:03.23569+00:00
-- url     : https://prove2.me/theorems/c735529b-a518-56af-b2b7-b192ef7652c4
-- title:
--   De Rham Crystal Two Reductions Agree Filtration Statement
-- statement:
--   Definitions and structural lemmas for De Rham Crystal Two Reductions Agree Filtration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamCrystalTwoReductionsAgreeFiltrationStatement.lean

import Mathlib
import Definitions.hex_c2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCrystalTwoReductionsAgreeFiltration
import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory


