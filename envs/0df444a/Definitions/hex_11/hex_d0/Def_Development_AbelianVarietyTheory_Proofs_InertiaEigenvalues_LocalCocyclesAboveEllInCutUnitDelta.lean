-- Prove2me | Definitions.hex_11.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesAboveEllInCutUnitDelta
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesAboveEllInCutUnitDelta
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:59:30.014055+00:00
-- url     : https://prove2.me/theorems/11d0c39b-b5a2-5fbc-9ec1-8ec7682fa8c4
-- title:
--   Local Cocycles Above Ell In Cut Unit Delta
-- statement:
--   Definitions and structural lemmas for Local Cocycles Above Ell In Cut Unit Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCocyclesAboveEllInCutUnitDelta.lean

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.Cut.LocalCocycleConstruction
open GlobalTheory.Cut.LocCoc
end GlobalTheory.Cut.LocalCocycleConstruction


