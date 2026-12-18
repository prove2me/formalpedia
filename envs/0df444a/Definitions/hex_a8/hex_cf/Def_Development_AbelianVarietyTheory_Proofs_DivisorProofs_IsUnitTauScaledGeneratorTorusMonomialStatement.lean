-- Prove2me | Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTauScaledGeneratorTorusMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTauScaledGeneratorTorusMonomialStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:33:11.039651+00:00
-- url     : https://prove2.me/theorems/a8cfaf42-009b-5a20-ad19-59112c263f71
-- title:
--   Is Unit Tau Scaled Generator Torus Monomial Statement
-- statement:
--   Definitions and structural lemmas for Is Unit Tau Scaled Generator Torus Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTauScaledGeneratorTorusMonomialStatement.lean

import Mathlib
import Definitions.hex_5a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTauScaledGeneratorTorusMonomial
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


