-- Prove2me | Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBase
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:07:04.301077+00:00
-- url     : https://prove2.me/theorems/b40f82fb-d8b5-5841-b950-9ddf04a27438
-- title:
--   Exists Periods Monomial Family Coords Over Base
-- statement:
--   Definitions and structural lemmas for Exists Periods Monomial Family Coords Over Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodsMonomialFamilyCoordsOverBase.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLawsStatement
import Definitions.hex_e1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataDifferBySymmBalancedFormOfPsiTauStatement
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCoordsBalancedSymmetricRootsStatement
import Definitions.hex_c0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPsiCoord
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
noncomputable section
namespace GlobalTheory.UCanon.Periods
end GlobalTheory.UCanon.Periods


