-- Prove2me | Definitions.hex_2d.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TeichmullerCharacterSpec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TeichmullerCharacterSpec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:21:15.480956+00:00
-- url     : https://prove2.me/theorems/2dd3fbbf-ac21-5e1b-b210-b70ae74e36fe
-- title:
--   Teichmuller Character Spec
-- statement:
--   Definitions and structural lemmas for Teichmuller Character Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TeichmullerCharacterSpec.lean

import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3


