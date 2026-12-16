-- Prove2me | Definitions.hex_c1.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PZSqFin
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PZSqFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:23.523549+00:00
-- url     : https://prove2.me/theorems/c126e69b-0339-5a7b-b132-67e60960a911
-- title:
--   PZSq Fin
-- statement:
--   Definitions and structural lemmas for PZSq Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PZSqFin.lean

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1
open scoped TensorProduct
local instance _p2m_local_instance_ecb94926f3_7 (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩


