-- Prove2me | Definitions.hex_aa.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_HomKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_HomKill
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:50.897705+00:00
-- url     : https://prove2.me/theorems/aa8c7b99-c519-5e96-b0a8-23ffd5e693cd
-- title:
--   Hom Kill
-- statement:
--   Definitions and structural lemmas for Hom Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/HomKill.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_d6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtConj
import Definitions.hex_2d.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ClKill
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_FixField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


