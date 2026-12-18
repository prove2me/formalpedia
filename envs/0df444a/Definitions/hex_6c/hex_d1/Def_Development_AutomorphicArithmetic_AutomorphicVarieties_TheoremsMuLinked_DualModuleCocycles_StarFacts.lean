-- Prove2me | Definitions.hex_6c.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_DualModuleCocycles_StarFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_DualModuleCocycles_StarFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:23:23.052494+00:00
-- url     : https://prove2.me/theorems/6cd15912-4c93-5568-93a7-3af6baded024
-- title:
--   Star Facts
-- statement:
--   Definitions and structural lemmas for Star Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/DualModuleCocycles/StarFacts.lean

import Definitions.hex_85.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_DualModuleCocycles_RepRSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.Pa UpperTheory.V.Th UpperTheory.V.Th.Coc
section
variable {l : ℕ} [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [Algebra ℤ_[l] O]
end


