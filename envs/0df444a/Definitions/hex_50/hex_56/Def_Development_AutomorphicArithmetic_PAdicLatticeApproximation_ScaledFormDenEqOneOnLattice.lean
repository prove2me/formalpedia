-- Prove2me | Definitions.hex_50.hex_56.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormDenEqOneOnLattice
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormDenEqOneOnLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:26.612651+00:00
-- url     : https://prove2.me/theorems/50566c0b-6599-53e8-9ef9-58e6f4e048b1
-- title:
--   Scaled Form Den Eq One On Lattice
-- statement:
--   Definitions and structural lemmas for Scaled Form Den Eq One On Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ScaledFormDenEqOneOnLattice.lean

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_64.hex_62.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowMulIntOfIsIntAfAlgebraMap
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


