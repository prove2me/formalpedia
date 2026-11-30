-- Prove2me | Definitions.hex_37.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:19.709862+00:00
-- url     : https://prove2.me/theorems/376348c7-a295-56a3-9247-440d84e1b6f1
-- title:
--   Exists Bisimplicial Shuffle Operators
-- statement:
--   Definitions and structural lemmas for Exists Bisimplicial Shuffle Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBisimplicialShuffleOperators.lean

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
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
namespace GlobalTheory.EZ.Shuf
noncomputable def shufRec (cone : ∀ a b n : ℕ, (bo a b ⟶ bo n n) →+ (bo a b ⟶ bo (n + 1) (n + 1))) (n : ℕ) :
    ∀ a b : ℕ, bo a b ⟶ bo n n :=
  Nat.rec (motive := fun n => ∀ a b : ℕ, bo a b ⟶ bo n n) (fun a b => idO a b 0 0)
    (fun n g a b => if a + b = n + 1 then
      cone a b n (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, dT a b x.1 x.2 ≫ g x.1 x.2) else 0) n
end GlobalTheory.EZ.Shuf


