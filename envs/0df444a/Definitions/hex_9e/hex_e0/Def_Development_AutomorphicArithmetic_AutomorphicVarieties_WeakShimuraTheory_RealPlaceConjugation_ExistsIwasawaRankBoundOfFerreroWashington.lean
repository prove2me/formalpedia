-- Prove2me | Definitions.hex_9e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_ExistsIwasawaRankBoundOfFerreroWashington
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_ExistsIwasawaRankBoundOfFerreroWashington
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:31.503617+00:00
-- url     : https://prove2.me/theorems/9ee0b515-239e-5d74-97b1-d413cb0dc330
-- title:
--   Exists Iwasawa Rank Bound Of Ferrero Washington
-- statement:
--   Definitions and structural lemmas for Exists Iwasawa Rank Bound Of Ferrero Washington, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/ExistsIwasawaRankBoundOfFerreroWashington.lean

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_44.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
import Definitions.hex_34.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_MuIff
import Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical


