-- Prove2me | Definitions.hex_e6.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_HalfPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_HalfPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T16:43:05.158135+00:00
-- url     : https://prove2.me/theorems/e631730a-2e77-50a7-94af-055bba6ecd47
-- title:
--   Half Pow
-- statement:
--   Definitions and structural lemmas for Half Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/HalfPow.lean

import Definitions.hex_dc.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeCont
import Definitions.hex_ce.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_TwWts
import Definitions.hex_b7.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_PtPair
import Definitions.hex_84.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AlgOfCyc
import Definitions.hex_b2.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AutBridge
import Definitions.hex_24.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_DenseRangeUnitsR
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CsdOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.CuspRep GlobalTheory.GalOfCusp


