-- Prove2me | Definitions.hex_da.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NormRam
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NormRam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:59.249625+00:00
-- url     : https://prove2.me/theorems/dae0c4ab-d120-5263-b709-a5a82a854350
-- title:
--   Norm Ram
-- statement:
--   Definitions and structural lemmas for Norm Ram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NormRam.lean

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published UpperTheory.V.Af.Bc
open UpperTheory.Gal.UnramifiedFromSplittingCriterion


