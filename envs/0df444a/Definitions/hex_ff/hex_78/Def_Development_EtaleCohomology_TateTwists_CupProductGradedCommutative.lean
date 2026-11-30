-- Prove2me | Definitions.hex_ff.hex_78.Def_Development_EtaleCohomology_TateTwists_CupProductGradedCommutative
-- name    : Development_EtaleCohomology_TateTwists_CupProductGradedCommutative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:22.40469+00:00
-- url     : https://prove2.me/theorems/ff78e7c7-90a0-52a1-bd1c-7aa9778d4923
-- title:
--   Cup Product Graded Commutative
-- statement:
--   Definitions and structural lemmas for Cup Product Graded Commutative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupProductGradedCommutative.lean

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
def LateralTheory.EtaleFoundations.CupProductGradedCommutative : Prop :=
  ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) (ν : Pair J I K), μ.IsFlip ν → ∀ (E : Spc) {n m k : ℤ} (h : n + m = k) (h' : m + n = k) a b, μ.cup E h a b = (n * m).negOnePow • ν.cup E h' b a


