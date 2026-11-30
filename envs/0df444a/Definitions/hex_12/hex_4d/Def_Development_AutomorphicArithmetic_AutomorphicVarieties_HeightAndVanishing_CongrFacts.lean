-- Prove2me | Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:19:29.564829+00:00
-- url     : https://prove2.me/theorems/124dc164-f328-536c-97e4-52f270fd3904
-- title:
--   Congr Facts
-- statement:
--   Definitions and structural lemmas for Congr Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CongrFacts.lean

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
section Loc
variable {O : Type} [CommRing O] [IsLocalRing O]
end Loc


