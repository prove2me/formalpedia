-- Prove2me | Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:16.292253+00:00
-- url     : https://prove2.me/theorems/1604b3ae-1aab-5954-8b22-9b5991edc2f7
-- title:
--   Flag Pair Chern Exchange Identity
-- statement:
--   Definitions and structural lemmas for Flag Pair Chern Exchange Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
namespace GlobalTheory.FlagRankTwo
def gs {S : Type*} [CommRing S] (k : ℕ) (x y : S) : S :=
  ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)
end GlobalTheory.FlagRankTwo
namespace GlobalTheory.FlagRankTwo
end GlobalTheory.FlagRankTwo
namespace GlobalTheory.FlagRankTwo
end GlobalTheory.FlagRankTwo


