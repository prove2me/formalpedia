-- Prove2me | Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:20:20.176625+00:00
-- url     : https://prove2.me/theorems/c6ecc0ce-ad58-541c-ad86-ed3941abf5ad
-- title:
--   Exists Denominator Of Lattice
-- statement:
--   Definitions and structural lemmas for Exists Denominator Of Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsDenominatorOfLattice.lean

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_9f.hex_54.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowSmulEqOfMemCompletedLattice
import Definitions.hex_ba.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorRationalTensor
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


