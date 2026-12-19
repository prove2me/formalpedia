-- Prove2me | Definitions.hex_19.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_FrobEigEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_FrobEigEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:41:46.50677+00:00
-- url     : https://prove2.me/theorems/19ec680f-a457-5ead-b58f-5895e2bdb88a
-- title:
--   Frob Eig Ex
-- statement:
--   Definitions and structural lemmas for Frob Eig Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CharacteristicPolynomialRoots/FrobEigEx.lean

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


