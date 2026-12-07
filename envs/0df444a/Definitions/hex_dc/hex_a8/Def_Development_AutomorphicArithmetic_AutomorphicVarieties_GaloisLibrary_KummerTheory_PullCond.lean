-- Prove2me | Definitions.hex_dc.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullCond
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullCond
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:09.541883+00:00
-- url     : https://prove2.me/theorems/dca8d414-ee40-5937-9066-40e05a13452d
-- title:
--   Pull Cond
-- statement:
--   Definitions and structural lemmas for Pull Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/PullCond.lean

import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_d6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtConj
import Definitions.hex_b9.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum


