-- Prove2me | Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:06:04.366347+00:00
-- url     : https://prove2.me/theorems/526f3a81-b886-5443-aa1e-199470070d27
-- title:
--   Exists Strict Henselian Absolutely Closed Local Ring
-- statement:
--   Definitions and structural lemmas for Exists Strict Henselian Absolutely Closed Local Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_30.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelLeIne
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
end


