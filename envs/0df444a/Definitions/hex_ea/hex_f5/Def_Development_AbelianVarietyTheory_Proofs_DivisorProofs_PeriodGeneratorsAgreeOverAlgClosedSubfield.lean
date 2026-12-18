-- Prove2me | Definitions.hex_ea.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodGeneratorsAgreeOverAlgClosedSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodGeneratorsAgreeOverAlgClosedSubfield
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:31:09.21566+00:00
-- url     : https://prove2.me/theorems/eaf5f72b-96ec-511b-8f80-dec75a003681
-- title:
--   Period Generators Agree Over Alg Closed Subfield
-- statement:
--   Definitions and structural lemmas for Period Generators Agree Over Alg Closed Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodGeneratorsAgreeOverAlgClosedSubfield.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_5c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDescent
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoOfLbIsoFieldExt
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.BaseDescent
end GlobalTheory.UCanon.BaseDescent


