-- Prove2me | Definitions.hex_59.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingEquivPowerSeriesPrescribedParameters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingEquivPowerSeriesPrescribedParameters
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:03:04.364479+00:00
-- url     : https://prove2.me/theorems/5973e284-1034-5739-8a6a-42af5ad24a29
-- title:
--   Exists Ring Equiv Power Series Prescribed Parameters
-- statement:
--   Definitions and structural lemmas for Exists Ring Equiv Power Series Prescribed Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingEquivPowerSeriesPrescribedParameters.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_28.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefficientFieldOfCharZero
import Definitions.hex_3d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SurjectiveOfResidueOfCotangent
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CohenChart
open IsLocalRing MvPowerSeries
end GlobalTheory.CohenChart
namespace GlobalTheory.CohenChart
open IsLocalRing MvPowerSeries
end GlobalTheory.CohenChart


