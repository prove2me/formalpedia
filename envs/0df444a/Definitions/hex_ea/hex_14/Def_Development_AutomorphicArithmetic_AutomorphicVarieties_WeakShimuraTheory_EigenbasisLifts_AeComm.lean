-- Prove2me | Definitions.hex_ea.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_AeComm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_AeComm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T11:54:25.684621+00:00
-- url     : https://prove2.me/theorems/ea14f3bb-777b-5991-93a4-df5061e343cc
-- title:
--   Ae Comm
-- statement:
--   Definitions and structural lemmas for Ae Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/AeComm.lean

import Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_SignLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Eb GlobalTheory.GalOfCusp


