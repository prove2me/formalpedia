-- Prove2me | Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:09:59.899426+00:00
-- url     : https://prove2.me/theorems/0ba7619b-9482-5067-999d-e6170c630be3
-- title:
--   Lattice Saturated At PAnd Prime To P
-- statement:
--   Definitions and structural lemmas for Lattice Saturated At PAnd Prime To P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/LatticeSaturatedAtPAndPrimeToP.lean

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct


