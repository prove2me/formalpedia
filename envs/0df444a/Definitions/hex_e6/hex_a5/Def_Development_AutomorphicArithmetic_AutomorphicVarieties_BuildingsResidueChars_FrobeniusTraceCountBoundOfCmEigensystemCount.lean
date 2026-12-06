-- Prove2me | Definitions.hex_e6.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfCmEigensystemCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfCmEigensystemCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:16:17.586639+00:00
-- url     : https://prove2.me/theorems/e6a5c9db-8600-515e-a5b7-8aa34923a354
-- title:
--   Frobenius Trace Count Bound Of Cm Eigensystem Count
-- statement:
--   Definitions and structural lemmas for Frobenius Trace Count Bound Of Cm Eigensystem Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FrobeniusTraceCountBoundOfCmEigensystemCount.lean

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_a1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicCharacterRestrictCmFieldEqCyclotomicPow
import Definitions.hex_ce.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelTwistCyclotomicPow
import Definitions.hex_6b.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsIrrTwistAndRepIsoOfTwistRepIso
import Definitions.hex_04.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TracesFromEigenvaluesRank3
import Definitions.hex_26.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapTraceEqSumRootsOfCharpolyMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af


