-- Prove2me | Definitions.hex_38.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_H5
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_H5
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:11:11.842339+00:00
-- url     : https://prove2.me/theorems/388c4c40-d981-5871-8fee-cbb9c98dd48b
-- title:
--   H5
-- statement:
--   Definitions and structural lemmas for H5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/H5.lean

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_39.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapEx
import Definitions.hex_2e.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapUniq
import Definitions.hex_8f.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwChOps
import Definitions.hex_65.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_ClosedJ
import Definitions.hex_f3.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LcOfKer
import Definitions.hex_9c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_Descend
import Definitions.hex_65.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_PhiTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp


