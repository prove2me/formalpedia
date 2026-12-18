-- Prove2me | Definitions.hex_9f.hex_54.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowSmulEqOfMemCompletedLattice
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowSmulEqOfMemCompletedLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:33.367491+00:00
-- url     : https://prove2.me/theorems/9f540de0-9eee-5a42-b149-c32a119e47f4
-- title:
--   Exists PPow Smul Eq Of Mem Completed Lattice
-- statement:
--   Definitions and structural lemmas for Exists PPow Smul Eq Of Mem Completed Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPPowSmulEqOfMemCompletedLattice.lean

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_64.hex_62.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowMulIntOfIsIntAfAlgebraMap
import Definitions.hex_64.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmul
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


