-- Prove2me | Definitions.hex_79.hex_20.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PrimeToPIsogenyOfAdelicEndoPreservingLattice
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_PrimeToPIsogenyOfAdelicEndoPreservingLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:58:51.651127+00:00
-- url     : https://prove2.me/theorems/7920372a-1b0f-5599-bcbf-be38fcc32890
-- title:
--   Prime To PIsogeny Of Adelic Endo Preserving Lattice
-- statement:
--   Definitions and structural lemmas for Prime To PIsogeny Of Adelic Endo Preserving Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/PrimeToPIsogenyOfAdelicEndoPreservingLattice.lean

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Definitions.hex_f7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open GlobalTheory.AdelicSim


