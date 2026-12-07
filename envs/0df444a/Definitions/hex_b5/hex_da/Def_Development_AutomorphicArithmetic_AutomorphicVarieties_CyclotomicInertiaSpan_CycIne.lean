-- Prove2me | Definitions.hex_b5.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:06.100709+00:00
-- url     : https://prove2.me/theorems/b5dabf50-7146-5c61-904f-3631135244d0
-- title:
--   Cyc Ine
-- statement:
--   Definitions and structural lemmas for Cyc Ine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CyclotomicInertiaSpan/CycIne.lean

import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
import Definitions.hex_0c.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycCompat
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
import Definitions.hex_40.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_IneFixRoots
import Definitions.hex_c3.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ClassIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.B1


