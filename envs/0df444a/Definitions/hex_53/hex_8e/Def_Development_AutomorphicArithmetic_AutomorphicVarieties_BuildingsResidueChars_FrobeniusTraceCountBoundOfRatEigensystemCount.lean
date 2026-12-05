-- Prove2me | Definitions.hex_53.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfRatEigensystemCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusTraceCountBoundOfRatEigensystemCount
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:48.581433+00:00
-- url     : https://prove2.me/theorems/538e20f5-a2b6-569f-9b56-972d250c110f
-- title:
--   Frobenius Trace Count Bound Of Rat Eigensystem Count
-- statement:
--   Definitions and structural lemmas for Frobenius Trace Count Bound Of Rat Eigensystem Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FrobeniusTraceCountBoundOfRatEigensystemCount.lean

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_84.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TracesFromEigenvaluesRank2
import Definitions.hex_26.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapTraceEqSumRootsOfCharpolyMap
import Definitions.hex_3c.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusPowResDegPlaceNorm
import Definitions.hex_71.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdmissibleOfNewformAttached
import Definitions.hex_e7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockConjugateRankThreeRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af


