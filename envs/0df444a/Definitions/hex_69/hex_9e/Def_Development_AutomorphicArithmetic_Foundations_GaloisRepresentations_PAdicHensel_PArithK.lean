-- Prove2me | Definitions.hex_69.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PArithK
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PArithK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:55:10.769265+00:00
-- url     : https://prove2.me/theorems/699e711f-18e0-559c-9ede-b7fc73c8cc90
-- title:
--   PArith K
-- statement:
--   Definitions and structural lemmas for PArith K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PArithK.lean

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_8a.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateSqrtNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1 UpperTheory.Gal.Int.Geo GlobalTheory.CongL
open scoped TensorProduct


