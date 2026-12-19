-- Prove2me | Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_RelKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_RelKill
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:21:44.167874+00:00
-- url     : https://prove2.me/theorems/f74bbdd2-5a5b-5da4-9184-b952d9ea781d
-- title:
--   Rel Kill
-- statement:
--   Definitions and structural lemmas for Rel Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/RelKill.lean

import Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_f5.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_TrPlus
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Eb GlobalTheory.GalOfCusp


