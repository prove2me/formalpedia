-- Prove2me | Definitions.hex_d2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondForm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:32:19.113186+00:00
-- url     : https://prove2.me/theorems/d2b78b3b-edaf-4e81-91ab-833401a7e348
-- title:
--   Inertia Restriction Polynomial Condition Second Form
-- statement:
--   Definitions and structural lemmas for Inertia Restriction Polynomial Condition Second Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaRestrictionPolynomialConditionSecondForm.lean

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.Cut.PolynomialInertiaAction
open GlobalTheory.Cut.PolyInertia
end GlobalTheory.Cut.PolynomialInertiaAction


