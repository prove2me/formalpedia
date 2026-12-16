-- Prove2me | Definitions.hex_cf.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PDiscInt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PDiscInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:38:27.095573+00:00
-- url     : https://prove2.me/theorems/cfafaa60-cbae-5254-8298-60ecd6e7f226
-- title:
--   PDisc Int
-- statement:
--   Definitions and structural lemmas for PDisc Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PDiscInt.lean

import Mathlib
import Definitions.hex_6f.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_DatExOf
import Definitions.hex_3f.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Coordinates
import Definitions.hex_91.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PDiscInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed
namespace UpperTheory.Gal.G1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end UpperTheory.Gal.G1


