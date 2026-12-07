-- Prove2me | Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:35.686482+00:00
-- url     : https://prove2.me/theorems/1189df33-5af8-548b-9319-a1f9bc2f46f6
-- title:
--   Sha Zm Card
-- statement:
--   Definitions and structural lemmas for Sha Zm Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/ShaZmCard.lean

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_b8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ShaFrom
import Definitions.hex_6a.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardHomQZ
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit UpperTheory.V UpperTheory.V.Kum UpperTheory.V.K


