-- Prove2me | Definitions.hex_b4.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_TrEqRe
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_TrEqRe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:24.246425+00:00
-- url     : https://prove2.me/theorems/b47fd981-8ea0-5ac9-ad5b-fe2a092aa1ae
-- title:
--   Tr Eq Re
-- statement:
--   Definitions and structural lemmas for Tr Eq Re, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/TrEqRe.lean

import Mathlib
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial GlobalTheory.UPel.HT GlobalTheory.LKGeo GlobalTheory.LKTrip
namespace UpperTheory.Gal.FixZ
variable {p : ℕ} [Fact p.Prime]
end UpperTheory.Gal.FixZ


