-- Prove2me | Definitions.hex_c9.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceNormNonzeroLogBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceNormNonzeroLogBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:00:55.952548+00:00
-- url     : https://prove2.me/theorems/c9e78003-8117-5e02-bd8b-7c8982805214
-- title:
--   Frobenius Trace Norm Nonzero Log Bound
-- statement:
--   Definitions and structural lemmas for Frobenius Trace Norm Nonzero Log Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FrobeniusTraceNormNonzeroLogBound.lean

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_30.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntEqProdOfGaloisPermutedIntegral
import Definitions.hex_72.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdicNormProdLeProdOfInjectiveClasses
import Definitions.hex_fd.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinTraceDifferenceLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af


