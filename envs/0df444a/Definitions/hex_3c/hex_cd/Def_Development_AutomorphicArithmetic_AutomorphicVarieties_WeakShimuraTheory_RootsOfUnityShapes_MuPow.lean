-- Prove2me | Definitions.hex_3c.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_MuPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_MuPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:23.04268+00:00
-- url     : https://prove2.me/theorems/3ccda7e5-fa3e-55c0-b2e9-120f83b04ae7
-- title:
--   Mu Pow
-- statement:
--   Definitions and structural lemmas for Mu Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RootsOfUnityShapes/MuPow.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_f5.hex_30.Def_GroundTheory_GlobalFields_CyclotomicCharacters_PadicUnitsLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws


