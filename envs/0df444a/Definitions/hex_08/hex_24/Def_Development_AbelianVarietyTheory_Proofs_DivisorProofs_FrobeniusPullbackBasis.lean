-- Prove2me | Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:50:02.808358+00:00
-- url     : https://prove2.me/theorems/08248fb6-3e25-5259-8f70-c542bda36840
-- title:
--   Frobenius Pullback Basis
-- statement:
--   Definitions and structural lemmas for Frobenius Pullback Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackBasis.lean

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory
namespace PDiv
variable {R R' M N : Type} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R' N]
end PDiv
namespace PDivGroup
end PDivGroup
end GlobalTheory


