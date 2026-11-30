-- Prove2me | Definitions.hex_ad.hex_ca.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupProductGradedCommutative
-- name    : Development_EtaleCohomology_TateTwists_EtaleTwistedCupProductGradedCommutative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:03.077309+00:00
-- url     : https://prove2.me/theorems/adcad07f-743e-5b1c-9e22-c948da884db4
-- title:
--   Etale Twisted Cup Product Graded Commutative
-- statement:
--   Definitions and structural lemmas for Etale Twisted Cup Product Graded Commutative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupProductGradedCommutative.lean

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
def LateralTheory.EtaleFoundations.EtaleTwistedCupProductGradedCommutative : Prop :=
  ∀ (q : ℕ) [NeZero q] (E : Spc) {n m i j : ℤ} (a : Ht q E n i) (b : Ht q E m j), cup q a b = (n * m).negOnePow • (cup q b a).cast (by ring) (by ring)


