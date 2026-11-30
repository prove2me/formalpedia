-- Prove2me | solution 1 for GlobalTheory.EZ.Shuf.shufRec_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:10.190412+00:00
-- url     : https://prove2.me/submissions/6c6a56be-edc1-45b2-913a-b7bc483fae36

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_37.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Shuf
namespace GlobalTheory.EZ.Shuf
theorem _root_.solution (cone : ∀ a b n : ℕ, (bo a b ⟶ bo n n) →+ (bo a b ⟶ bo (n + 1) (n + 1))) (n a b : ℕ) :
    shufRec cone (n + 1) a b = if a + b = n + 1 then
      cone a b n (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, dT a b x.1 x.2 ≫ shufRec cone n x.1 x.2) else 0 := rfl
end GlobalTheory.EZ.Shuf
