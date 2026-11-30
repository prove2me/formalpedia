-- Prove2me | Definitions.hex_26.hex_b7.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionPairingCupUnique
-- name    : Development_EtaleCohomology_TateTwists_EtaleTwistResolutionPairingCupUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:55.368851+00:00
-- url     : https://prove2.me/theorems/26b766fe-a569-5eb3-8cd8-7d9728f7c1ee
-- title:
--   Etale Twist Resolution Pairing Cup Unique
-- statement:
--   Definitions and structural lemmas for Etale Twist Resolution Pairing Cup Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistResolutionPairingCupUnique.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleTwistResolutionPairingCupUnique : Prop :=
  ∀ (q : ℕ) [NeZero q] (i j : ℤ), IsTwPair (twPair q i j) ∧ ∀ (k : ℤ), i + j = k → ∀ μ ν : Pair (res _ (tw q i)) (res _ (tw q j)) (res _ (tw q k)), IsTwPair μ → IsTwPair ν → ∀ (E : Spc) {n m w : ℤ} (h : n + m = w), μ.cup E h = ν.cup E h


