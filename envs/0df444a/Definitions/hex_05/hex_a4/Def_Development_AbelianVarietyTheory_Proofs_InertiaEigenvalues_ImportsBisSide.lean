-- Prove2me | Definitions.hex_05.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisSide
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisSide
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:50.719503+00:00
-- url     : https://prove2.me/theorems/05a4bf44-3d26-5d9a-9e69-9c8d9dcacd33
-- title:
--   Imports Bis Side
-- statement:
--   Definitions and structural lemmas for Imports Bis Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisSide.lean

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSumOfInputs
import Definitions.hex_26.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParOfTwist
import Definitions.hex_79.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistInvOfCharLawsMultOne
import Definitions.hex_6d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.AdmTame
open Polynomial
end GlobalTheory.AdmTame


