-- Prove2me | Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:45:28.685349+00:00
-- url     : https://prove2.me/theorems/5a1b5760-7522-53be-bdc5-e839142665e2
-- title:
--   Tame Any At Place
-- statement:
--   Definitions and structural lemmas for Tame Any At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameAnyAtPlace.lean

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEqStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReductionTeichmullerEmbeddingAtLocalisatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
end GlobalTheory.TypeLeaf


