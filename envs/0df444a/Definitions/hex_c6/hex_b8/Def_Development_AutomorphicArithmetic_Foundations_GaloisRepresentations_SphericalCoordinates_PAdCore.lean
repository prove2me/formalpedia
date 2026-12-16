-- Prove2me | Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PAdCore
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PAdCore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:38:09.697614+00:00
-- url     : https://prove2.me/theorems/c6b8cf3e-f9de-560a-832e-78245164147a
-- title:
--   PAd Core
-- statement:
--   Definitions and structural lemmas for PAd Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PAdCore.lean

import Definitions.hex_79.hex_20.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PrimeToPIsogenyOfAdelicEndoPreservingLattice
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FormScalarOfAdelicEndoPreservingLattice
import Definitions.hex_f3.hex_a8.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsUnitTrivOfSimilitudeFactor
import Definitions.hex_42.hex_f3.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_OneTmulMemCompletedLatticeIff
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsRationalEquivOfIsPlace
import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
namespace UpperTheory.Gal.W2
open GlobalTheory.AdelicSim
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
end UpperTheory.Gal.W2


