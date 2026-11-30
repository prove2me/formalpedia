-- Prove2me | Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:29:37.839424+00:00
-- url     : https://prove2.me/theorems/3bb00b79-7d33-5f1d-9db5-1c3a039e867e
-- title:
--   At Prime
-- statement:
--   Definitions and structural lemmas for At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AtPrime.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_c2.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaDecompSign
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_3f.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_PsiReal
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ChiFacts
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_13.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


