-- Prove2me | Definitions.hex_82.hex_8e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormCongrModNOfUnitCongr
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormCongrModNOfUnitCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:22:18.015273+00:00
-- url     : https://prove2.me/theorems/828ef719-ff98-51cc-9eec-594900fbad8a
-- title:
--   Scaled Form Congr Mod NOf Unit Congr
-- statement:
--   Definitions and structural lemmas for Scaled Form Congr Mod NOf Unit Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ScaledFormCongrModNOfUnitCongr.lean

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_50.hex_56.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormDenEqOneOnLattice
import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntAfIntCast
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


