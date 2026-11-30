-- Prove2me | Definitions.hex_04.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrank
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:34:55.832563+00:00
-- url     : https://prove2.me/theorems/040c460f-5366-4252-a9a9-d6cc19c2a184
-- title:
--   Finite Card Torsion Quot Smul Top Le Pow Finrank
-- statement:
--   Definitions and structural lemmas for Finite Card Torsion Quot Smul Top Le Pow Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCardTorsionQuotSmulTopLePowFinrank.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.TorsionCount
variable {R : Type} [CommRing R] [IsDedekindDomain R]
variable {M : Type} [AddCommGroup M] [Module R M]
end GlobalTheory.TorsionCount


