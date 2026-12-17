-- Prove2me | Definitions.hex_18.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSpreadLatticeMapSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSpreadLatticeMapSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:57:33.990681+00:00
-- url     : https://prove2.me/theorems/18cbfbee-11f8-53ae-a23d-97573a86327f
-- title:
--   Torus Spread Lattice Map Surjective
-- statement:
--   Definitions and structural lemmas for Torus Spread Lattice Map Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusSpreadLatticeMapSurjective.lean

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_d3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSpecBaseChangeMapEqOfFieldExtensionStatement
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomTrivialModPowStatement
import Definitions.hex_45.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomExtOfEqModMaximalIdealPowStatement
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquare
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactor
import Definitions.hex_a8.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionTraitSurjective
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Poinc.Sep.Spz
end GlobalTheory.Poinc.Sep.Spz


