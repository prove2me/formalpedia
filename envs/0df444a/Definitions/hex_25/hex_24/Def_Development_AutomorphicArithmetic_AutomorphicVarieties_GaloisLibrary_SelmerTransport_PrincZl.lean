-- Prove2me | Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_PrincZl
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_PrincZl
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:12:50.193813+00:00
-- url     : https://prove2.me/theorems/25244c45-4fec-4f39-959e-b1e7ff3618d7
-- title:
--   Princ Zl
-- statement:
--   Definitions and structural lemmas for Princ Zl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/PrincZl.lean

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_f5.hex_30.Def_GroundTheory_GlobalFields_CyclotomicCharacters_PadicUnitsLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base


