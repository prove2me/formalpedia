-- Prove2me | Definitions.hex_83.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExtCocycle
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExtCocycle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:44.548539+00:00
-- url     : https://prove2.me/theorems/83829e20-7290-52e4-ad54-22b6cec27a95
-- title:
--   Ext Cocycle
-- statement:
--   Definitions and structural lemmas for Ext Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/ExtCocycle.lean

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_cb.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExistsGen
import Definitions.hex_a0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_VanishCyc
import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum


