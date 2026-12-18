-- Prove2me | Definitions.hex_5f.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_ExistsSeparatingElement
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_ExistsSeparatingElement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:06:26.285521+00:00
-- url     : https://prove2.me/theorems/5f86c42b-1e55-5340-aa86-ecf8943a8007
-- title:
--   Exists Separating Element
-- statement:
--   Definitions and structural lemmas for Exists Separating Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CharacteristicPolynomialRoots/ExistsSeparatingElement.lean

import Definitions.hex_93.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_LeKerPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC Formalism.MainNotions.N ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp


