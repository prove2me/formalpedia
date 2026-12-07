-- Prove2me | Definitions.hex_72.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_MuChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_MuChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:09.49635+00:00
-- url     : https://prove2.me/theorems/72b8a470-2b10-5827-99d7-f90cf34f2a15
-- title:
--   Mu Char
-- statement:
--   Definitions and structural lemmas for Mu Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusDensity/MuChar.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_36.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RayChar
import Definitions.hex_c1.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_FrobDense
import Definitions.hex_2b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_QuadFacts
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open scoped Pointwise


