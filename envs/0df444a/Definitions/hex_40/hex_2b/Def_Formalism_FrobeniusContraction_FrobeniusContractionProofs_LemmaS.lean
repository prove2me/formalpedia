-- Prove2me | Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
-- name    : Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:09:30.586441+00:00
-- url     : https://prove2.me/theorems/402b7391-2cb1-4b93-8ad3-aa3ed3fb70c0
-- title:
--   Lemma S
-- statement:
--   Definitions and structural lemmas for Lemma S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LemmaS.lean

import Definitions.hex_30.hex_5a.Def_Formalism_FrobeniusContraction_StatementTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.WachCohomologyFacts.PLemmaS
open Formalism.WachCohomologyFacts.Top
def lift (ℓ : ℕ) (a : ℤ) (x : ZMod ℓ) : ℤ := ((x - (a : ZMod ℓ)).val : ℤ) + a
end Formalism.WachCohomologyFacts.PLemmaS


