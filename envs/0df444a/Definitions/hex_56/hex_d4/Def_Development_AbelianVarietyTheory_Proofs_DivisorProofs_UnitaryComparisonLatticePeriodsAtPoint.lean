-- Prove2me | Definitions.hex_56.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryComparisonLatticePeriodsAtPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryComparisonLatticePeriodsAtPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:23:16.759817+00:00
-- url     : https://prove2.me/theorems/56d43d16-9d97-5b12-814b-9b23ba801852
-- title:
--   Unitary Comparison Lattice Periods At Point
-- statement:
--   Definitions and structural lemmas for Unitary Comparison Lattice Periods At Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryComparisonLatticePeriodsAtPoint.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_23.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedLatticeDataClosedPointStatement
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
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace GlobalTheory
end GlobalTheory


