-- Prove2me | Definitions.hex_bf.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RootChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RootChar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:28.829001+00:00
-- url     : https://prove2.me/theorems/bf53e92b-7a25-5824-a330-7ad19673905d
-- title:
--   Root Char
-- statement:
--   Definitions and structural lemmas for Root Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusDensity/RootChar.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_PrincZl
import Definitions.hex_5a.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_DvrIntClosure
import Mathlib.NumberTheory.Padics.AddChar
import Definitions.hex_73.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ReducedCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
section SlopeTestRemainingChoices
open Polynomial
end SlopeTestRemainingChoices


