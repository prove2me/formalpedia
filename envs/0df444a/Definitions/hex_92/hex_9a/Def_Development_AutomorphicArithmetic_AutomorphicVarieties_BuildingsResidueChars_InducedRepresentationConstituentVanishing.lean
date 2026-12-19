-- Prove2me | Definitions.hex_92.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedRepresentationConstituentVanishing
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedRepresentationConstituentVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:17:50.968789+00:00
-- url     : https://prove2.me/theorems/929a969a-f434-5666-bc67-a30f4762983a
-- title:
--   Induced Representation Constituent Vanishing
-- statement:
--   Definitions and structural lemmas for Induced Representation Constituent Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InducedRepresentationConstituentVanishing.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_3b.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ScNorm
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2
open scoped Pointwise


