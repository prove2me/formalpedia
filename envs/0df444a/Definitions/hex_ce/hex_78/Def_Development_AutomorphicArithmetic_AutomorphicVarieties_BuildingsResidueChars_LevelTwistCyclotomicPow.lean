-- Prove2me | Definitions.hex_ce.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelTwistCyclotomicPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelTwistCyclotomicPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:12.060368+00:00
-- url     : https://prove2.me/theorems/ce78a5d5-e325-5de0-bda5-c625915b4110
-- title:
--   Level Twist Cyclotomic Pow
-- statement:
--   Definitions and structural lemmas for Level Twist Cyclotomic Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LevelTwistCyclotomicPow.lean

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidal
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToZModPowKummerEqIff
import Definitions.hex_ef.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsCrysAtCyclotomicZpowRestrictDecompositionGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af


